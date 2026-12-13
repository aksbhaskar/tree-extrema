"""Audit the finite proof's structural reductions, using only exact integers.

Run python -B audit_trees.py 14 for a short check, or 20 for the full audit.
No exponent pair is sampled. This tests the graph transformations separately
from the real inequalities. The free-tree generator comes from tree_bounds.
"""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor

import tree_bounds as tb


def require(test, *context):
    if not test:
        raise AssertionError(context)


def distances(n, edges):
    """Check a simple tree and calculate distances directly from every vertex."""
    require(len(edges) == n - 1, "edge count", n, edges)
    adj = [[] for _ in range(n)]
    for u, v in edges:
        require(0 <= u < n and 0 <= v < n and u != v, "edge", u, v)
        adj[u].append(v)
        adj[v].append(u)
    matrix = []
    for source in range(n):
        row = [-1] * n
        row[source] = 0
        queue = [source]
        for u in queue:
            for v in adj[u]:
                if row[v] == -1:
                    row[v] = row[u] + 1
                    queue.append(v)
        # A connected n-vertex multigraph with n-1 edges is a simple tree.
        require(len(queue) == n, "disconnected", edges)
        matrix.append(row)
    return adj, list(map(len, adj)), list(map(max, matrix)), matrix


def canonical_code(adj, centers):
    """Parentheses, sorted at each vertex. Split the center edge if present."""
    def side(u, parent):
        parts = sorted(side(v, u) for v in adj[u] if v != parent)
        return b"(" + b"".join(parts) + b")"

    if len(centers) == 1:
        return b"S" + side(centers[0], -1)
    a, b = centers
    return b"D" + b"".join(sorted((side(a, b), side(b, a))))


def lists_of_order(n):
    """Generate widths first. At the end recover every eligible mark."""
    for delta in range(3, n):
        def grow(widths, remaining, marks):
            if remaining == 0:
                for mark in marks:
                    yield widths, delta, mark
                return
            m = widths[-1]
            cap = delta if m == 1 else m * (delta - 1)
            for nxt in range(2, min(remaining, cap) + 1):
                new = marks + (len(widths) - 1,) if nxt >= delta else marks
                yield from grow(widths + (nxt,), remaining - nxt, new)

        for first in (1, 2):
            yield from grow((first,), n - first, ())


def expected_layers(widths, delta, mark):
    """Use one-at-a-time assignment to minimum loads, independently of divmod."""
    result = []
    for i, m in enumerate(widths[:-1]):
        remaining = widths[i + 1]
        ds = [0] if m == 1 else [1] * m
        if i == mark:
            remaining -= delta - ds[0]
            ds[0] = delta
        while remaining:
            j = ds.index(min(ds))
            require(ds[j] < delta, "level capacity", widths, delta, i)
            ds[j] += 1
            remaining -= 1
        result.append(tuple(sorted(ds)))
    result.append((1,) * widths[-1])
    return tuple(result)


def validate_constructions(n):
    profiles = {}
    for widths, delta, mark in lists_of_order(n):
        D = 2 * (len(widths) - 1) + widths[0] - 1
        R = (D + 1) // 2
        steps = [(s, i == mark) for i, s in enumerate(widths[1:])]
        edges = tb.realize(D, delta, steps)
        _, deg, ecc, _ = distances(n, edges)
        require((min(ecc), max(ecc), max(deg)) == (R, D, delta),
                "profile geometry", widths, delta, mark, edges)
        layers = tuple(tuple(sorted(d for d, e in zip(deg, ecc) if e == R + i))
                       for i in range(len(widths)))
        require(layers == expected_layers(widths, delta, mark),
                "balanced degrees", widths, delta, mark, layers)
        key = (widths, delta, mark)
        require(key not in profiles, "repeated input", key)
        profiles[key] = layers
    return profiles


def balance(degrees, marked):
    """Perform the actual unit transfers without a closed-form average."""
    cap = [degrees[-1]] if marked else []
    free = list(degrees[:-1] if marked else degrees)
    count = 0
    while free and free[-1] - free[0] >= 2:
        free[0] += 1
        free[-1] -= 1
        free.sort()
        count += 1
    return tuple(free + cap), count


def check_lower(deg, ecc, matrix, centers, profiles, seen, stats):
    delta = max(deg)
    D = max(ecc)
    R = min(ecc)
    layers = [[] for _ in range(D // 2 + 1)]
    for v, d in enumerate(deg):
        i = min(matrix[c][v] for c in centers)
        require(ecc[v] == R + i and i < len(layers), "level eccentricity", v)
        layers[i].append(d)
    widths = tuple(map(len, layers))
    require(all(m >= 2 for m in widths[1:]), "two paths", widths)
    for ds in layers:
        ds.sort()
    marks = [i for i, ds in enumerate(layers[:-1]) if ds[-1] == delta]
    require(marks, "no cap", widths)
    for mark in marks:
        key = (widths, delta, mark)
        require(key in profiles, "inadmissible extracted list", key)
        seen.add(key)
        target = profiles[key]
        stats["marks"] += 1
        changes = 0
        for i, ds in enumerate(layers):
            result, moves = balance(ds, i == mark)
            require(result == target[i], "failed balancing", key, i, ds, result)
            changes += moves
        stats["transfers"] += changes
        stats["strict_lower"] += int(changes > 0)


def check_move(edges, adj, deg, ecc, p, x, stats):
    """Verify the hypotheses for the strict lower estimate on the gain."""
    n = len(deg)
    a, b, D = p[0], p[-1], len(p) - 1
    leaves = {v for v in adj[x] if deg[v] == 1}
    s = len(leaves)
    e = ecc[x]
    require(s >= 1 and s + 1 == deg[x] and not leaves.intersection(p), "children")
    require(e + 1 <= D <= 2 * e, "gap", e, D)
    changed = [(u, v) for u, v in edges if u not in leaves and v not in leaves]
    changed.extend((a, v) for v in leaves)
    _, after, new, _ = distances(n, changed)
    expected = list(deg)
    expected[x], expected[a] = expected[a], expected[x]
    require(after == expected, "degrees after move", x, a)
    require(deg[a] == deg[b] == 1 and ecc[a] == ecc[b] == new[a] == D,
            "old endpoints")
    require(new[b] == max(new) == D + 1, "far endpoint")
    for v in range(n):
        if v in leaves:
            require(ecc[v] == e + 1 and new[v] == D + 1, "leaf", v)
        else:
            require(new[v] >= ecc[v], "lost eccentricity", v)
    stats["moves"] += 1
    stats["single_leaf"] += int(s == 1)


def check_spine(deg, ecc, p, stats, diameters):
    """Sort, concentrate and compare the actual spine up to reflection."""
    n, D, delta = len(deg), len(p) - 1, max(deg)
    c, k = delta - 2, n - D - 1
    load = [deg[u] - 2 for u in p[1:-1]]
    require(c <= k <= c * (D - 1) and max(load) == c and sum(load) == k,
            "spine capacity", load)
    diameters.add((delta, D))
    order = sorted(range(D - 1), key=lambda i: (-ecc[p[i + 1]], i))
    es = [ecc[p[i + 1]] for i in order]
    require(es == [D - 1 - j // 2 for j in range(D - 1)], "spine order")
    t = [load[j] for j in order]
    strict = False
    for j in range(1, len(t)):
        while j and t[j - 1] < t[j]:
            strict |= es[j - 1] > es[j]
            t[j - 1], t[j] = t[j], t[j - 1]
            j -= 1
    # Move a unit from the last nonempty site to the first site with room.
    while True:
        partial = [i for i, r in enumerate(t) if 0 < r < c]
        if len(partial) <= 1:
            break
        i, j = partial[0], partial[-1]
        require(es[i] >= es[j] and t[i] > t[j] - 1, "marginal gain")
        t[i] += 1
        t[j] -= 1
        strict = True
    target = [min(c, max(0, k - c * j)) for j in range(D - 1)]
    require(t == target, "fill rule", load, t, target)
    canonical = [0] * len(load)
    for i, group in zip(order, target):
        canonical[i] = group
    require((not strict) == (load == canonical or load == canonical[::-1]),
            "equality case", load, canonical, strict)
    stats["spines"] += 1
    stats["optimal_fixed_D_spines"] += int(not strict)


def audit_order(n):
    profiles = validate_constructions(n)
    codes, marks, diameters = set(), set(), set()
    stats = Counter()
    for edges in tb.free_trees(n):
        try:
            adj, deg, ecc, matrix = distances(n, edges)
            D, R = max(ecc), min(ecc)
            centers = [u for u, e in enumerate(ecc) if e == R]
            require(R == (D + 1) // 2 and len(centers) == 1 + D % 2, "center")
            if len(centers) == 2:
                require(centers[1] in adj[centers[0]], "center edge")
            code = canonical_code(adj, centers)
            require(code not in codes, "isomorphic duplicate", code)
            codes.add(code)
            if max(deg) <= 2:
                require(D == n - 1, "path")
                continue
            check_lower(deg, ecc, matrix, centers, profiles, marks, stats)
            a = ecc.index(D)
            b = matrix[a].index(D)
            left, right = matrix[a], matrix[b]
            p = [None] * (D + 1)
            farthest = None
            depth = 0
            for v in range(n):
                require(ecc[v] == max(left[v], right[v]), "endpoint rule", v)
                twice = left[v] + right[v] - D
                require(twice >= 0 and twice % 2 == 0, "path projection", v)
                if twice == 0:
                    p[left[v]] = v
                elif deg[v] >= 2 and twice > depth:
                    depth, farthest = twice, v
            require(None not in p and all(v in adj[u] for u, v in zip(p, p[1:])),
                    "longest path")
            if farthest is None:
                check_spine(deg, ecc, p, stats, diameters)
            else:
                check_move(edges, adj, deg, ecc, p, farthest, stats)
        except Exception as error:
            raise AssertionError((n, edges, str(error))) from error
    require(len(codes) == tb.COUNTS[n], "tree count", n, len(codes))
    require(marks == set(profiles), "profiles absent", set(profiles) - marks)
    feasible = {(delta, d) for delta in range(3, n) for d in range(2, n)
                if delta - 2 <= n - d - 1 <= (delta - 2) * (d - 1)}
    require(diameters == feasible, "spine diameters", feasible ^ diameters)
    require(stats["optimal_fixed_D_spines"] == len(feasible), "fixed D uniqueness")
    require(stats["spines"] + stats["moves"] + 1 == len(codes), "partition")
    stats["trees"] = len(codes)
    stats["paths"] = 1
    stats["profiles"] = len(profiles)
    stats["single_center_profiles"] = sum(w[0] == 1 for w, d, j in profiles)
    return n, stats


def audit(limit, workers=1):
    require(2 <= limit <= 20 and workers >= 1, "orders 2 through 20 only")
    totals = Counter()
    orders = range(2, limit + 1)
    def report(it):
        for n, counts in it:
            totals.update(counts)
            print(f"n={n:2} trees={counts['trees']:6} moves={counts['moves']:6} "
                  f"spines={counts['spines']:6} profiles={counts['profiles']:5} OK",
                  flush=True)
    if workers == 1:
        report(map(audit_order, orders))
    else:
        with ProcessPoolExecutor(max_workers=workers) as pool:
            report(pool.map(audit_order, orders))
    print("Totals")
    for key in sorted(totals):
        print(f"  {key} = {totals[key]:,}")
    return totals


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("limit", type=int, nargs="?", default=12)
    parser.add_argument("--workers", type=int, default=1)
    args = parser.parse_args()
    audit(args.limit, args.workers)
