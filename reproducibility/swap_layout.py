"""Online layouts for unit-weight monotone replacement groups.

Requests are nonempty, equal-size sets of integer chunk labels. Different
groups have disjoint alphabets. Along each group's hidden line of versions,
each replacement exchanges original chunks for equally many fresh chunks.
Only the sets, in arrival order, are passed to layout_stream.
"""

from bisect import bisect_left
from collections.abc import Iterable, Iterator
from itertools import islice

Request = frozenset[int]
Layout = tuple[int, ...]


class _Component:
    def __init__(self, samples: list[Request]):
        self.versions = list(dict.fromkeys(samples))
        self.labels = set().union(*self.versions)
        self.origin = self.versions[0]
        self.anchor = self.versions[1] if len(self.versions) > 1 else None
        self.by_coordinate = {self.coordinate(s): s for s in self.versions}
        self.keys = sorted(self.by_coordinate)
        self.gaps: dict[tuple[int, int], Layout] = {}
        self.layouts: dict[Request, Layout] = {}
        self._build_sample(0, len(self.keys) - 1, ())

    def coordinate(self, request: Request) -> int:
        first = len(self.origin - request)
        if self.anchor is None:
            return first
        distance = len(self.origin - self.anchor)
        second = len(self.anchor - request)
        if abs(first - distance) == second:
            return first
        if first + distance == second:
            return -first
        raise ValueError("The observed sets do not lie on a replacement line")

    def _build_sample(self, low: int, high: int, parent: Layout) -> None:
        keys = self.keys
        common = self.by_coordinate[keys[low]] & self.by_coordinate[keys[high]]
        path = parent + tuple(sorted(common.difference(parent)))
        if low == high:
            self.layouts[self.by_coordinate[keys[low]]] = path
            return

        # Weighted median of the gaps, whose weights are coordinate distances.
        boundary = low
        width = keys[high] - keys[low]
        while 2 * (keys[boundary + 1] - keys[low]) < width:
            boundary += 1
        left, right = keys[boundary:boundary + 2]
        intersection = self.by_coordinate[left] & self.by_coordinate[right]
        self.gaps[left, right] = path + tuple(sorted(intersection.difference(path)))
        self._build_sample(low, boundary, path)
        self._build_sample(boundary + 1, high, path)

    def insert(self, request: Request) -> Layout:
        if self.anchor is None:
            self.anchor = request
        position = self.coordinate(request)
        index = bisect_left(self.keys, position)
        if position in self.by_coordinate:
            raise ValueError("Different versions share a coordinate")

        if index == 0 or index == len(self.keys):
            neighbor = self.keys[0] if index == 0 else self.keys[-1]
            endpoints = min(neighbor, position), max(neighbor, position)
            self.gaps[endpoints] = tuple(sorted(request & self.by_coordinate[neighbor]))
            path = tuple(sorted(request))
        else:
            left, right = self.keys[index - 1:index + 1]
            common = self.gaps.pop((left, right))
            left_only = tuple(sorted((request & self.by_coordinate[left]).difference(common)))
            right_only = tuple(sorted((request & self.by_coordinate[right]).difference(common)))
            self.gaps[left, position] = common + left_only
            self.gaps[position, right] = common + right_only
            path = common + left_only + right_only

        self.keys.insert(index, position)
        self.by_coordinate[position] = request
        self.versions.append(request)
        self.labels.update(request)
        self.layouts[request] = path
        return path


def _initial_components(requests: list[Request]) -> list[_Component]:
    parts: list[tuple[set[int], list[Request]]] = []
    for request in dict.fromkeys(requests):
        labels, versions = set(request), [request]
        untouched = []
        for other_labels, other_versions in parts:
            if request.isdisjoint(other_labels):
                untouched.append((other_labels, other_versions))
            else:
                labels.update(other_labels)
                versions.extend(other_versions)
        parts = untouched + [(labels, versions)]
    return [_Component(versions) for _, versions in parts]


def layout_stream(requests: Iterable[Request], window: int) -> Iterator[Layout]:
    """Yield one permutation per arrival. Only the first window is buffered."""
    if window < 1:
        raise ValueError("window must be positive")
    stream = iter(requests)
    first = list(islice(stream, window))
    components = _initial_components(first)
    committed = {r: path for component in components for r, path in component.layouts.items()}
    for request in first:
        yield committed[request]

    for request in stream:
        if request not in committed:
            touched = [c for c in components if not request.isdisjoint(c.labels)]
            if len(touched) == 1:
                path = touched[0].insert(request)
            else:
                # Two disconnected endpoints can meet when an interior version arrives.
                samples = [s for c in touched for s in c.versions] + [request]
                component = _Component(samples)
                components = [c for c in components if c not in touched] + [component]
                path = component.layouts[request]
            committed[request] = path
        yield committed[request]
