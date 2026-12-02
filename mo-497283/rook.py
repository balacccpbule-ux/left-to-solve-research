"""Exact rook polynomials with holes that block line of sight."""
from collections import defaultdict
from math import comb, factorial


def add_scaled(target, poly, scale=1, shift=0):
    target.extend([0] * max(0, shift + len(poly) - len(target)))
    for exponent, count in enumerate(poly):
        target[shift + exponent] += scale * count


def multiply(a, b):
    result = []
    for i, count in enumerate(a):
        add_scaled(result, b, count, i)
    return result


def row_runs(cells):
    """Map each cell to its maximal consecutive run in its row."""
    result = {}
    last_row = last_col = None
    run = -1
    for row, col in sorted(cells):
        if row != last_row or col != last_col + 1:
            run += 1
        result[row, col] = run
        last_row, last_col = row, col
    return result


def rook_polynomial(board):
    """Return the coefficients in ascending order. Coordinates are integer pairs."""
    cells = set(board)
    if not cells:
        return [1]
    row = row_runs(cells)
    col = row_runs((c, r) for r, c in cells)
    edges = [(row[r, c], col[c, r]) for r, c in cells]
    if len(set(row.values())) < len(set(col.values())):
        edges = [(v, h) for h, v in edges]
    neighbors = defaultdict(list)
    for h, v in edges:
        neighbors[h].append(1 << v)
    # dp[S] counts placements occupying precisely the column runs in S.
    dp = {0: 1}
    for choices in neighbors.values():
        after = dict(dp)
        for occupied, count in dp.items():
            for bit in choices:
                if not occupied & bit:
                    target = occupied | bit
                    after[target] = after.get(target, 0) + count
        dp = after
    poly = [0] * (1 + max(mask.bit_count() for mask in dp))
    for mask, count in dp.items():
        poly[mask.bit_count()] += count
    return poly


def rectangle(a, b):
    return [comb(a,j) * comb(b,j) * factorial(j) for j in range(min(a,b)+1)]


def band_lengths(indices):
    bands = []
    previous = None
    for index in sorted(indices):
        if previous is None or index != previous + 1:
            bands.append(0)
        bands[-1] += 1
        previous = index
    return bands


def band_polynomials(bands, leaves):
    # result[s] counts the local choices after reserving s vertices for
    # the core. The reserved vertices themselves are also chosen here.
    result = [[1]]
    for size in bands:
        after = [[] for _ in range(len(result) + size)]
        for reserved in range(size+1):
            local = rectangle(size-reserved, leaves)
            for previous, poly in enumerate(result):
                add_scaled(after[previous+reserved], multiply(poly,local),
                           comb(size,reserved))
        result = after
    return result


def corridor_polynomial(height, width, full_rows, full_cols):
    """Polynomial for cells (r,c) with r in full_rows or c in full_cols."""
    rows, cols = set(full_rows), set(full_cols)
    if height < 0 or width < 0 or not rows <= set(range(height)) or not cols <= set(range(width)):
        raise ValueError("Dimensions and corridor indices must describe a finite grid.")
    h = band_polynomials(band_lengths(rows), width - len(cols))
    v = band_polynomials(band_lengths(cols), height - len(rows))
    result = []
    for s, (a,b) in enumerate(zip(h,v)):
        add_scaled(result, multiply(a,b), factorial(s), s)
    return result
