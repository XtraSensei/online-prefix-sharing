"""Bounded-degree omission graph and the far-pair witness used in the manuscript."""

from collections import Counter


class WitnessGraph:
    def __init__(self, anchor, radius, tolerance, incidence_limit):
        if radius < 1 or tolerance < 4 or incidence_limit < 1:
            raise ValueError("Positive radius, tolerance at least four, and positive limit required.")
        self.anchor = frozenset(anchor)
        self.radius = radius
        self.tolerance = tolerance
        self.incidence_limit = incidence_limit
        self.adjacency = {}
        self.incidence = Counter()
        self.saturated = set()

    def ball(self, root, radius):
        reached = {root}
        frontier = {root}
        for _ in range(radius):
            following = set()
            for v in frontier:
                following.update(self.adjacency.get(v, ()))
            following -= reached
            if not following:
                break
            reached.update(following)
            frontier = following
        return reached

    def templates(self):
        base = self.anchor.difference(self.saturated)
        yield base
        for v in self.adjacency:
            yield base.difference(self.ball(v, 2 * self.radius))

    def observe(self, row):
        """Return the inserted witness, or the empty tuple when the row is predicted."""
        missing = self.anchor.difference(self.saturated, row)
        if len(missing) <= self.tolerance:
            return ()
        neighborhoods = {}
        for v in self.adjacency:
            neighborhoods[v] = self.ball(v, 2 * self.radius)
            if len(missing.difference(neighborhoods[v])) <= self.tolerance:
                return ()
        width = self.tolerance // 4
        for v in sorted(missing):
            near = missing.intersection(self.ball(v, self.radius))
            if len(near) >= width:
                far = missing.difference(neighborhoods.get(v, {v}))
                witness = sorted(near)[:width] + sorted(far)[:width]
                break
        else:
            witness = sorted(missing)[:2 * width]
        for v in witness:
            self.adjacency.setdefault(v, set()).update(x for x in witness if x != v)
            self.incidence[v] += 1
            if self.incidence[v] == self.incidence_limit:
                self.saturated.add(v)
        return tuple(witness)
