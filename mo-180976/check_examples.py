"""Compare the progression algorithm with explicit weighted spanning-tree sums."""
from collections import Counter
from itertools import combinations, product
from math import prod

from histogram import frequencies


def spanning_trees(n, edges):
    trees = []
    for indices in combinations(range(len(edges)), n - 1):
        reached = {0}
        while True:
            previous = len(reached)
            for i in indices:
                a, b = edges[i]
                if a in reached or b in reached:
                    reached.update((a, b))
            if len(reached) == previous:
                break
        if len(reached) == n:
            trees.append(indices)
    return trees


def check():
    checked = 0
    for n in range(2, 5):
        possible = list(combinations(range(n), 2))
        for edge_count in range(n - 1, len(possible) + 1):
            for edges in combinations(possible, edge_count):
                trees = spanning_trees(n, edges)
                if not trees:
                    continue
                for N in range(1, 4):
                    expected = Counter()
                    for weights in product(range(1, N + 1), repeat=edge_count):
                        value = sum(prod(weights[i] for i in tree) for tree in trees)
                        expected[value] += 1
                    for root in range(n):
                        result = frequencies(n, edges, N, root)
                        if result != expected or sum(result.values()) != N ** edge_count:
                            raise ValueError((n, edges, N, root))
                        checked += 1
    print(f"Matched explicit weighted spanning-tree counts in {checked} graph/palette/root cases.")


if __name__ == "__main__":
    check()
