"""Run one foreground command tree under the project's aggregate Windows memory limit."""
import ctypes as ct
from ctypes import wintypes as wt
import os
import shutil
import subprocess
import sys


LIMIT_BYTES = 32_000_000_000
JOB_NAME = r"Local\PrefixSharingFormalization32GB"
JOB_MEMORY = 0x200
KILL_ON_JOB_CLOSE = 0x2000
EXTENDED_LIMITS = 9
ACTIVE_PROCESS = 0x8
MAX_VERIFIER_PROCESSES = 2
PROCESS_WORKING_SET = 8 * 1024**3


class BasicLimits(ct.Structure):
    _fields_ = [
        ("process_time", ct.c_int64), ("job_time", ct.c_int64), ("flags", wt.DWORD),
        ("min_working_set", ct.c_size_t), ("max_working_set", ct.c_size_t),
        ("active_processes", wt.DWORD), ("affinity", ct.c_size_t),
        ("priority", wt.DWORD), ("scheduling", wt.DWORD),
    ]


class ExtendedLimits(ct.Structure):
    _fields_ = [
        ("basic", BasicLimits), ("io_counters", ct.c_uint64 * 6),
        ("process_memory", ct.c_size_t), ("job_memory", ct.c_size_t),
        ("peak_process_memory", ct.c_size_t), ("peak_job_memory", ct.c_size_t),
    ]


def checked(ok):
    if not ok:
        raise ct.WinError(ct.get_last_error())
    return ok


def set_resident_limit(kernel, proc):
    """Set and read back the resident working-set ceiling while the process is suspended."""
    size, ptr = ct.c_size_t, ct.POINTER
    query = kernel.GetProcessWorkingSetSizeEx
    query.argtypes = (wt.HANDLE, ptr(size), ptr(size), ptr(wt.DWORD))
    set_size = kernel.SetProcessWorkingSetSizeEx
    set_size.argtypes = (wt.HANDLE, size, size, wt.DWORD)
    smallest, largest, flags = size(), size(), wt.DWORD()
    checked(query(proc, ct.byref(smallest), ct.byref(largest), ct.byref(flags)))
    checked(set_size(proc, min(smallest.value, PROCESS_WORKING_SET), PROCESS_WORKING_SET, 0x4))
    checked(query(proc, ct.byref(smallest), ct.byref(largest), ct.byref(flags)))
    if largest.value > PROCESS_WORKING_SET or not flags.value & 0x4:
        raise RuntimeError("Windows did not confirm the hard working-set limit.")


def peak_resident(kernel, proc):
    class Counters(ct.Structure):
        _fields_ = [("size", wt.DWORD), ("faults", wt.DWORD),
                    ("peak_working_set", ct.c_size_t), ("working_set", ct.c_size_t),
                    ("other", ct.c_size_t * 6)]
    read = kernel.K32GetProcessMemoryInfo
    read.argtypes = (wt.HANDLE, ct.POINTER(Counters), wt.DWORD)
    counters = Counters()
    counters.size = ct.sizeof(counters)
    checked(read(proc, ct.byref(counters), counters.size))
    return counters.peak_working_set


def run_kernel_child(args, cwd, env):
    """The verifier runs one foreground compiler at a time, inside its parent's job."""
    import _winapi
    kernel = ct.WinDLL("kernel32", use_last_error=True)
    kernel.ResumeThread.argtypes = (wt.HANDLE,)
    kernel.ResumeThread.restype = wt.DWORD
    startup = subprocess.STARTUPINFO()
    startup.dwFlags = subprocess.STARTF_USESTDHANDLES
    startup.hStdInput, startup.hStdOutput, startup.hStdError = (
        _winapi.GetStdHandle(i) for i in (-10, -11, -12)
    )
    argv = list(map(str, args))
    proc, thread, _, _ = _winapi.CreateProcess(
        argv[0], subprocess.list2cmdline(argv), None, None, True, 0x00000004,
        env, str(cwd), startup,
    )
    try:
        try:
            set_resident_limit(kernel, proc)
            if kernel.ResumeThread(thread) == 0xFFFFFFFF:
                raise ct.WinError(ct.get_last_error())
        except BaseException:
            _winapi.TerminateProcess(proc, 1)
            raise
        while _winapi.WaitForSingleObject(proc, 250) == 258:
            pass
        code = _winapi.GetExitCodeProcess(proc)
        if code:
            raise subprocess.CalledProcessError(code, argv)
        return peak_resident(kernel, proc)
    finally:
        _winapi.CloseHandle(thread)
        _winapi.CloseHandle(proc)


def require_project_job():
    """Fail closed if an internal worker is started directly or under a different budget."""
    if os.name != "nt":
        raise RuntimeError("The project verifier requires the Windows aggregate Job limit.")
    kernel = ct.WinDLL("kernel32", use_last_error=True)
    kernel.OpenJobObjectW.argtypes = (wt.DWORD, wt.BOOL, wt.LPCWSTR)
    kernel.OpenJobObjectW.restype = wt.HANDLE
    kernel.GetCurrentProcess.restype = wt.HANDLE
    kernel.IsProcessInJob.argtypes = (wt.HANDLE, wt.HANDLE, ct.POINTER(wt.BOOL))
    kernel.QueryInformationJobObject.argtypes = (wt.HANDLE, ct.c_int, wt.LPVOID, wt.DWORD, wt.LPVOID)
    kernel.CloseHandle.argtypes = (wt.HANDLE,)
    job = kernel.OpenJobObjectW(0x0004, False, JOB_NAME)  # JOB_OBJECT_QUERY
    if not job:
        raise RuntimeError("No project memory job. Start verification through check.py.")
    try:
        active = wt.BOOL()
        checked(kernel.IsProcessInJob(kernel.GetCurrentProcess(), job, ct.byref(active)))
        limits = ExtendedLimits()
        checked(kernel.QueryInformationJobObject(job, EXTENDED_LIMITS, ct.byref(limits),
                                                  ct.sizeof(limits), None))
        if (not active.value or limits.job_memory != LIMIT_BYTES
                or limits.basic.flags != (JOB_MEMORY | KILL_ON_JOB_CLOSE | ACTIVE_PROCESS)
                or limits.basic.active_processes != MAX_VERIFIER_PROCESSES):
            raise RuntimeError("The verifier is outside the expected 32 GB job.")
    finally:
        kernel.CloseHandle(job)


def main(argv):
    verifying = bool(argv and argv[0] == "--verification")
    if verifying:
        argv = argv[1:]
    if os.name != "nt" or not argv:
        raise SystemExit("Usage on Windows: python run_limited.py PROGRAM [ARG ...]")
    import _winapi
    kernel = ct.WinDLL("kernel32", use_last_error=True)

    def bind(name, result, *args):
        func = getattr(kernel, name)
        func.restype, func.argtypes = result, args
        return func

    handle, word, ptr = wt.HANDLE, wt.DWORD, wt.LPVOID
    create = bind("CreateJobObjectW", handle, ptr, wt.LPCWSTR)
    configure = bind("SetInformationJobObject", wt.BOOL, handle, ct.c_int, ptr, word)
    query = bind("QueryInformationJobObject", wt.BOOL, handle, ct.c_int, ptr, word, ptr)
    assign = bind("AssignProcessToJobObject", wt.BOOL, handle, handle)
    resume = bind("ResumeThread", word, handle)
    close = bind("CloseHandle", wt.BOOL, handle)

    def read_limits():
        info = ExtendedLimits()
        checked(query(job, EXTENDED_LIMITS, ct.byref(info), ct.sizeof(info), None))
        return info

    program = shutil.which(argv[0])
    if program is None:
        raise SystemExit(f"Executable unavailable: {argv[0]}")
    ct.set_last_error(0)
    job = checked(create(None, JOB_NAME))
    exists = ct.get_last_error() == 183
    try:
        if exists:
            raise SystemExit("Another verification tree already owns the memory budget.")
        limits = ExtendedLimits()
        limits.basic.flags = JOB_MEMORY | KILL_ON_JOB_CLOSE
        if verifying:
            limits.basic.flags |= ACTIVE_PROCESS
            limits.basic.active_processes = MAX_VERIFIER_PROCESSES
        limits.job_memory = LIMIT_BYTES
        checked(configure(job, EXTENDED_LIMITS, ct.byref(limits), ct.sizeof(limits)))
        effective = read_limits()
        if effective.job_memory != LIMIT_BYTES or effective.basic.flags != limits.basic.flags:
            raise RuntimeError("Windows did not confirm the requested hard limit.")
        print(f"Windows Job aggregate commit limit: {effective.job_memory} bytes", flush=True)
        if verifying:
            if effective.basic.active_processes != MAX_VERIFIER_PROCESSES:
                raise RuntimeError("Windows did not confirm the process count limit.")
            print(f"At most {MAX_VERIFIER_PROCESSES} active processes; hard resident ceiling per process: "
                  f"{PROCESS_WORKING_SET} bytes", flush=True)
        startup = subprocess.STARTUPINFO()
        startup.dwFlags = subprocess.STARTF_USESTDHANDLES
        startup.hStdInput, startup.hStdOutput, startup.hStdError = (
            _winapi.GetStdHandle(i) for i in (-10, -11, -12)
        )
        # No user code executes before assignment. Child processes inherit membership.
        proc, thread, _, _ = _winapi.CreateProcess(
            program, subprocess.list2cmdline([program, *argv[1:]]), None, None,
            True, 0x00000004, None, None, startup,
        )
        try:
            try:
                checked(assign(job, proc))
                if verifying:
                    set_resident_limit(kernel, proc)
                if resume(thread) == 0xFFFFFFFF:
                    raise ct.WinError(ct.get_last_error())
            except BaseException:
                _winapi.TerminateProcess(proc, 1)
                raise
            while _winapi.WaitForSingleObject(proc, 250) == 258:
                pass
            result = _winapi.GetExitCodeProcess(proc)
            if verifying:
                print(f"Verifier worker peak resident working set: {peak_resident(kernel, proc)} bytes", flush=True)
            print(f"Windows Job peak aggregate commit: {read_limits().peak_job_memory} bytes",
                  flush=True)
            return result
        finally:
            _winapi.CloseHandle(thread)
            _winapi.CloseHandle(proc)
    finally:
        close(job)


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
