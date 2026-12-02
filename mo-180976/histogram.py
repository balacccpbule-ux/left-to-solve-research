"""Exact frequencies of principal Laplacian cofactors for independent edge weights 1..N."""
from collections import Counter
from itertools import product
from typing import Iterable, Tuple


def determinant(matrix):
    """Fraction-free Gaussian elimination (Bareiss), including singular matrices."""
    a = [row[:] for row in matrix]
    sign = previous = 1
    for k in range(len(a) - 1):
        pivot = next((i for i in range(k, len(a)) if a[i][k]), None)
        if pivot is None:
            return 0
        if pivot != k:
            a[k], a[pivot] = a[pivot], a[k]
            sign = -sign
        for i in range(k + 1, len(a)):
            for j in range(k + 1, len(a)):
                a[i][j] = (a[k][k] * a[i][j] - a[i][k] * a[k][j]) // previous
        previous = a[k][k]
    return sign * a[-1][-1] if a else 1


def frequencies(vertices: int, edges: Iterable[Tuple[int, int]], N: int, root: int = 0):
    """Return {determinant: multiplicity} for a labelled simple graph."""
    if vertices < 2 or N < 1 or not 0 <= root < vertices:
        raise ValueError("Expected at least two vertices, positive N and a root in the graph.")
    edges = [tuple(sorted(edge)) for edge in edges]
    if any(not 0 <= a < b < vertices for a, b in edges) or len(set(edges)) != len(edges):
        raise ValueError("Edges must be distinct unordered pairs of different vertices.")
    pivot = next((edge for edge in edges if root in edge), None)
    if pivot is None:
        raise ValueError("The selected root needs an incident edge.")
    edges.remove(pivot)
    vertices_kept = [i for i in range(vertices) if i != root]
    index = {v: i for i, v in enumerate(vertices_kept)}
    p = index[next(v for v in pivot if v != root)]
    progressions = Counter()
    for weights in product(range(1, N + 1), repeat=len(edges)):
        mat = [[0] * len(index) for _ in index]
        for (a, b), weight in zip(edges, weights):
            if a != root:
                mat[index[a]][index[a]] += weight
            if b != root:
                mat[index[b]][index[b]] += weight
            if a != root and b != root:
                mat[index[a]][index[b]] -= weight
                mat[index[b]][index[a]] -= weight
        base = determinant(mat)
        mat[p][p] += 1
        progressions[base, determinant(mat) - base] += 1

    result = Counter()
    for (base, step), times in progressions.items():
        if step == 0:
            result[base] += times * N
        else:
            for x in range(1, N + 1):
                result[base + step * x] += times
    return dict(sorted(result.items()))


if __name__ == "__main__":
    triangle = frequencies(3, [(0, 1), (1, 2), (2, 0)], 2)
    assert triangle == {3: 1, 5: 3, 8: 3, 12: 1}
    print(triangle)
