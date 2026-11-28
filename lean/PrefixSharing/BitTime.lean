import PrefixSharing.Protocol

/-! Bit-time convention for Theorem 4.1. A single finite binary tape program
must compute all service decisions. One invocation per request only contributes
a factor n. A view can equivalently be reconstructed by replaying its history. -/
namespace PrefixSharing
namespace BitTime
open Finset

inductive Symbol | blank | zero | one deriving DecidableEq
inductive Direction | left | right | stay deriving DecidableEq
structure Tape where
  left : List Symbol
  right : List Symbol

structure Machine (q : ℕ) where
  start : Fin q
  step : Fin q → Symbol → Option (Fin q × Symbol × Direction)

def move (t : Tape) (write : Symbol) : Direction → Tape
  | .stay => ⟨t.left, write :: t.right.tail⟩
  | .right => ⟨write :: t.left, t.right.tail⟩
  | .left => ⟨t.left.tail, t.left.headD .blank :: write :: t.right.tail⟩

def run {q} (M : Machine q) : ℕ → Fin q → Tape → Option Tape
  | 0, _, _ => none
  | n+1, state, t =>
    match M.step state (t.right.headD .blank) with
    | none => some t
    | some (s,w,d) => run M n s (move t w d)

def bits (n : ℕ) : List Bool := List.ofFn (fun (i : Fin (n.log2+1)) => n.testBit i)
def frame (bs : List Bool) := List.replicate bs.length true ++ false :: bs
def sequence {α : Type} (encode : α → List Bool) (xs : List α) : List Bool :=
  frame (bits xs.length) ++ xs.flatMap (fun x => frame (encode x))

def requestBits (s : Request) : List Bool := sequence bits (s.sort (· ≤ ·))
def actionBits (a : Action) := frame (bits a.slot) ++ sequence bits a.order
def viewBits (v : View) :=
  frame (bits v.size.n) ++ frame (bits v.size.k) ++ frame (bits (min v.size.w v.size.n)) ++
    frame (sequence requestBits v.revealed) ++ sequence actionBits v.past

def asSymbol : Bool → Symbol | false => .zero | true => .one
def output (t : Tape) := (t.right.takeWhile (· != .blank)).map (· == .one)

/-- W is clamped to n for the input to a uniform program; a larger buffer
reveals exactly the same stream. Decisions for persistent caches have no
eviction advice in their output or their history. -/
def Polynomial (A : Policy) : Prop :=
  ∃ (q : ℕ) (M : Machine q) (c d : ℕ), ∀ (p : Size) (I : Input p),
    p.valid → normalized p I → ∀ i < p.n,
    let stream := List.ofFn I
    let v : View := ⟨p, stream.take (visible p .rolling i), play p .rolling A stream i⟩
    ∃ t, run M (c*(p.n+p.k+1)^d+1) M.start ⟨[], (viewBits v).map asSymbol⟩ = some t ∧
      output t = actionBits (A v) ∧ (A v).keep = []
end BitTime
end PrefixSharing
