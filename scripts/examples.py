"""Small independent examples for Sections 8, 11 and 12. No external packages."""
from itertools import combinations, product


def has_clique(vertices, size, edges):
    """Brute force without using the intended slots."""
    return any(all(frozenset(pair) in edges for pair in combinations(group, 2))
               for group in combinations(vertices, size))


def check_projection(vertices, displays, costs, size, accept):
    fixed = {frozenset(p) for display in displays for p in combinations(display, 2)}
    assert len(costs) == len(set(costs))
    positives = 0
    for mask in range(1 << len(costs)):
        edges = fixed.difference(e for i, e in enumerate(costs) if not mask >> i & 1)
        found = has_clique(vertices, size, edges)
        assert found == accept(mask), (mask, found)
        positives += int(found)
    return len(vertices), 1 << len(costs), positives


def chunks():
    # One control tile checks that the two letters XOR to 3.
    def data(i, a):
        return [(i, 0, a // 2), (i, 1, a % 2)]

    vertices = list(product(range(2), repeat=3)) + [('control', a) for a in range(4)]
    displays = [data(0, a) + data(1, 3 ^ a) + [('control', a)] for a in range(4)]
    costs = [frozenset(data(i, a)) for i in range(2) for a in range(4)]

    def accepts(mask):
        return any((mask >> a) & (mask >> (4 + (3 ^ a))) & 1 for a in range(4))

    result = check_projection(vertices, displays, costs, 5, accepts)
    assert result == (12, 256, 175)
    return result


def shared_positions():
    # Six-cycle split into three induced matchings of two edges each.
    # A marker chooses a matching. Each row requires its unique flag.
    vertices = list(range(9))
    flags = [frozenset((i, (i + 1) % 6)) for i in range(6)]
    displays = []
    for i in range(3):
        positions = flags[i] | flags[i + 3]
        assert len(positions) == 4
        assert [j for j, pair in enumerate(flags) if pair <= positions] == [i, i + 3]
        displays.append(list(positions) + [6 + i])

    def accepts(mask):
        return any((mask >> i) & (mask >> (i + 3)) & 1 for i in range(3))

    result = check_projection(vertices, displays, flags, 5, accepts)
    assert result == (9, 64, 37)
    return result


def rank_cuts():
    # The second question depends on the first. Each cut uses a
    # special gate with three inputs, plus ordinary AND and OR gates.
    def rank(x):
        a, b, c, _ = x
        return 2 * a + (c if a else b)

    def ports(i, x):
        a, b, c, d = x
        return ((a, b, d), (a, c, d), (b, c, d), (a, b, c))[i]

    def output(x):
        i = rank(x)
        return int(sum(ports(i, x)) >= (1, 3, 1, 3)[i])

    def cut(i, x):
        return int(rank(x) > i or (rank(x) == i and output(x)))

    def count(i, x):
        return sum(ports(i, x))

    def potential(x, unit):
        return (3 + unit) * rank(x) + count(rank(x), x)

    pairs = 0
    falls = 0
    words = list(product((0, 1), repeat=4))
    for a in words:
        for z in words:
            if not all(i <= j for i, j in zip(a, z)):
                continue
            pairs += 1
            falls += int(output(a) > output(z))
            i = rank(a)
            assert i <= rank(z) and cut(i, z) >= output(z)
            assert all(cut(j, a) <= cut(j, z) for j in range(4))
            for unit in [1, 7, 100]:
                delta = potential(z, unit) - potential(a, unit)
                assert delta >= count(i, z) - count(i, a) + unit * (cut(i, z) - output(z))
    assert pairs == 81 and falls > 0
    return pairs, falls


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so the tests are active.")
    for name, case in [("Chunk projection", chunks), ("Shared positions", shared_positions)]:
        n, cases, positive = case()
        print(f"{name}: {n} vertices, {cases} inputs, {positive} accepted, all matched.")
    checked, drops = rank_cuts()
    print(f"Rank cuts: {checked} comparable pairs, {drops} output drops. All cuts and costs passed.")
