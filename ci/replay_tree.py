"""Independent check of every rank, time interval and tail in the tree ledgers.

All ordinary Decimal arithmetic in the replay uses ceiling unless explicitly
rounded down. The correctly rounded transcendental operations and sqrt are
widened by an adjacent representable number. We bound failure directly, without
subtracting a success probability near 1. No generator code or search is used.
"""

from decimal import (Context, Decimal as D, MAX_EMAX, MIN_EMIN,
                     ROUND_CEILING, ROUND_FLOOR, localcontext)
from fractions import Fraction as Q
from functools import lru_cache
from itertools import accumulate
import json
from math import comb
from pathlib import Path
import sys


GRID = 65536
UNIT = 10**9
UP = Context(prec=70, rounding=ROUND_CEILING, Emin=MIN_EMIN, Emax=MAX_EMAX)
DOWN = UP.copy()
DOWN.rounding = ROUND_FLOOR
ZERO, ONE = D(0), D(1)
LOG2_LO = DOWN.next_minus(DOWN.ln(2))
LOG2_HI = UP.next_plus(UP.ln(2))

# K, 1000L, 1000theta, singleton and high budgets in thousandths,
# 100C, J0, log2(theta) lower fraction, log2(C) upper fraction, low budgets.
SPEC = {
    7: [7, 5800, 1800, 140, 4, 2630, 43, 11, 13, 19, 4, 356],
    8: [8, 5900, 1700, 140, 2, 941, 22, 13, 17, 13, 4, 358],
    9: [9, 7000, 1800, 112, 1, 2833, 32, 11, 13, 29, 6, 55, 149, 98, 54, 20, 8, 2, 1],
    10: [10, 7200, 1700, 130, 1, 1819, 23, 19, 25, 21, 5, 45, 125, 95, 60, 32, 8, 3, 1],
}
PROFILES = {
    'k7_fulltree_exact': (7, 79),
    'k7_tree': (7, 265), 'k8_fulltree': (8, 64), 'k8_tree': (8, 128),
    'k9': (9, 128), 'k10': (10, 64),
}
DEPTH_SPEC = [7, 5800, 1800, 140, 4, 2630, 38, 11, 13, 19, 4, 356]
NATURAL = {7: '10.0989', 8: '11.5416', 9: '12.9843', 10: '14.4270'}
X_SPEC = [7, 7500, 2600, 190, 2, 799, 0, 11, 8, 3, 1, 308]


def check(ok, message):
    if not ok:
        raise ValueError(message)


def invalid_number(token):
    raise ValueError(f'expected integer, got {token}')


def read_ledger(path):
    raw = path.read_bytes()
    data = json.loads(raw, parse_float=invalid_number, parse_constant=invalid_number)
    canonical = (json.dumps(data, indent=2, sort_keys=True) + '\n').encode()
    # Includes detection of duplicate object keys and alternative encodings.
    check(raw == canonical, f'{path} is not canonical JSON')
    return data


@lru_cache(maxsize=None)
def log_floor(rank):
    if (rank & (rank - 1)) == 0:
        return GRID * (rank.bit_length() - 1)
    log = D(rank).ln()
    lo = DOWN.multiply(GRID, DOWN.divide(log.next_minus(), LOG2_HI))
    hi = GRID * (log.next_plus() / LOG2_LO)
    check(int(lo) == int(hi), f'inconclusive log floor for {rank}')
    return int(lo)


@lru_cache(maxsize=None)
def coefficients(rank):
    return [D(comb(rank, t)) for t in range(rank // 2 + 1, rank + 1)]


def losses(length, ranks):
    """Direct sum from floor(n/2)+1 to n, including the last term."""
    inverse = ONE / length
    powers = [ONE]
    for _ in range(ranks[-1]):
        powers.append(powers[-1] * inverse)
    return [sum((c * powers[t] for t, c in enumerate(coefficients(n), n // 2 + 1)), ZERO)
            for n in ranks]


def envelope(length, exponent):
    """Bound starting with t = 2**exponent + 1 using binom(n,t) <= 4**t / 2."""
    check(length > 4, 'geometric envelope requires L > 4')
    q = power = 4 / length
    for _ in range(exponent):
        power *= power
    return q * power / DOWN.multiply(2, DOWN.subtract(ONE, q))


def singleton_rate(length, mass):
    return DOWN.multiply(length, mass).copy_negate().exp().next_plus()


def low_rates(costs, ranks, mass, exact, *, power_split=False):
    # If the root rank is fixed, only it and [0, floor(root/2)] are needed.
    # For a range, all initial low ranks are possible. In either case the
    # children of n occupy contiguous positions 0..floor(n/2) in the table.
    if power_split:
        # Both powers are increasing. Bound E / E^0.58 as E^0.42 directly.
        logs = [cost.ln().next_plus() for cost in costs]
        weights = [(value * D('0.58')).exp().next_plus() for value in logs]
        prices = [(value * D('0.42')).exp().next_plus() for value in logs]
    else:
        weights = prices = [cost.sqrt().next_plus() for cost in costs]
    sums = [ZERO, ZERO]
    for rank, weight in zip(ranks, weights):
        sums.append(weight + max(sums[:rank // 2 + 1]))
    norm = sums[-1] if exact else max(sums)
    return [norm * price / mass for price in prices]


def verify_tail(tail, k, supplementary=False, *, depth=False):
    row = X_SPEC if supplementary else DEPTH_SPEC if depth else SPEC[k]
    check(set(tail) == {'spec', 'C_hi'} and tail['spec'] == row
          and all(type(n) is int for n in tail['spec']), 'wrong tail specification')
    _, l, th, m0, mh, cap, j0, vn, vd, un, ud, *low = row
    check(sum(low) + m0 + mh == 500, 'tail budget')
    check(th**vd > (1 << vn) * 1000**vd and cap**ud < (1 << un) * 100**ud,
          'tail logarithm comparisons')
    # A finite-rank group may spend the smaller K=7 budget for large x.
    check(row[0] <= k, 'tail exceeds budget')
    rate, v, u = Q(1000 * row[0], l), Q(vn, vd), Q(un, ud)
    check(rate > 1 / v, 'tail does not improve with x')
    if not supplementary:
        levels = j0 if depth else j0 + 1
        check(rate > 1 and v * (rate * (j0 - 1) - levels - 1) >= u,
              'tail must cover all x >= 0, J >= J0')
    length, theta = D(l) / 1000, D(th) / 1000
    r0 = singleton_rate(length, D(m0) / 1000)
    if not supplementary:
        check(r0 * 10000 <= {7: 4441, 8: 4379, 9: 4566, 10: 3922}[k], 'singleton tail cap')

    def factor(rho):
        den = DOWN.subtract(ONE, theta * rho)
        check(rho >= 0 and den > 0, 'divergent MGF')
        return (ONE - rho) / den

    ranks = range(2, 65)
    costs = losses(length, ranks)
    if k <= 8 or supplementary:
        # Rank zero already wins. A path ending without a singleton can
        # only decrease the product because all the factors are >= 1.
        products = [ONE, factor(r0)]
        for n, rho in zip(ranks, low_rates(costs, ranks, D(low[0]) / 1000, False)):
            products.append(factor(rho) * max(products[:n // 2 + 1]))
        base, first = max(products), 7
    else:
        limits = {9: [3711, 4305, 3194, 1529, 340, 8],
                  10: [4287, 4845, 3022, 1193, 164, 65]}[k]
        base, first = factor(r0), 9
        for j, mass in enumerate(low, 1):
            if j <= 6:
                loss = max(costs[n - 2] for n in range((1 << (j-1)) + 1, (1 << j) + 1))
                bound = D(limits[j-1]) / 10000
            else:
                loss = envelope(length, j - 2)
                bound = D('1e-5') if j == 7 else D('1e-6')
            rho = loss * 1000 / mass
            check(rho <= bound, f'level {j} exceeds Lean rate cap')
            base *= factor(rho)

    # Subsequent high rates at most halve. Every finite product of
    # (1 - theta*rho_j) is >= 1 - sum theta*rho_j.
    power = 1 << (first - 2)
    check(4 * 4000**power <= l**power, 'high rate decay')
    first_rate = envelope(length, first - 2) * 2000 / mh
    den = DOWN.subtract(ONE, 2 * theta * first_rate)
    check(den > 0, 'infinite product denominator')
    if k >= 9 and not supplementary:
        check(ONE / den <= D('1.001'), 'infinite product exceeds Lean factor')
    product = base / den * UNIT
    check(type(tail['C_hi']) is int
          and tail['C_hi'] - 1 < product <= tail['C_hi'] <= cap * (UNIT // 100),
          'invalid product upper bound')
    return rate, v, u


def failure(length, rounds, m0, mh, rank, exact, *, tight_lo=None):
    """Time-major maximization of failure, over every legal adaptive child."""
    ranks = [*range(2, rank // 2 + 1), rank] if exact else list(range(2, 64))
    mass = D(5000 - m0 - mh) / 10000
    rates = low_rates(losses(length, ranks), ranks, mass, exact, power_split=tight_lo is not None)
    r0 = singleton_rate(length, D(m0) / 10000)
    check(max(rates + [r0]) < 1, 'invalid retry rate')
    # Use the upper rate as the parameter of the dominating geometric
    # process. The increasing failure function in that parameter is then
    # evaluated with BOTH coefficients rounded up.
    transitions = [(rho, ONE - rho, n // 2) for n, rho in zip(ranks, rates)]
    prev = [ZERO] + [ONE] * (len(ranks) + 1)
    worst = [ONE]
    for _ in range(rounds):
        prefix = list(accumulate(prev, max))
        prev = [ZERO, prev[1] * r0] + [
            r * prev[i] + p * prefix[child] for i, (r, p, child) in enumerate(transitions, 2)
        ]
        worst.append(max(prev))
    if exact:
        return prev[-1]

    # Only after maximizing low-state failures for each remaining time
    # do we prepend the high levels. A skipped level is padded by a wait.
    for j in range(6, rank.bit_length()):
        if tight_lo is not None and j <= 8:
            first = tight_lo if rank < (1 << (j + 1)) else 1 << j
            loss = max(losses(length, range(first, 1 << (j + 1))))
        else:
            loss = envelope(length, j - 1)
        r = loss * (1 << (j - 5)) * 10000 / mh
        check(r < 1, f'invalid high rate at level {j}')
        series = [ONE]
        for value in worst[:-1]:
            series.append(r * series[-1] + (ONE - r) * value)
        worst = series
    return worst[-1]


def verify_ledger(data, profile):
    with localcontext(UP):
        return replay(data, profile)


def replay(data, profile):
    k, last_exact = PROFILES[profile]
    depth = profile == 'k7_fulltree_exact'
    j0 = DEPTH_SPEC[6] if depth else SPEC[k][6]
    check(set(data) == {'K', 'K_ln_upper', 'J0', 'profile', 'ok', 'tail', 'x_tail', 'groups',
                        'total_boxes', 'max_ratio_hi'}, 'unexpected ledger fields')
    check(data['ok'] is True and data['profile'] == profile and data['K'] == k
          and data['J0'] == j0 and data['K_ln_upper'] == NATURAL[k], 'incorrect metadata')
    check(k / LOG2_LO <= D(NATURAL[k]) and k > 2 * LOG2_HI, 'natural log or rank-one bound')
    tails = [verify_tail(data['tail'], k, depth=depth), verify_tail(data['x_tail'], k, True)]
    # For bit length J0, the power of two itself is already in the rank tail.
    stop = (1 << (j0 - 1)) - 1 if depth else 1 << (j0 - 1)
    next_rank, total, worst = 2, 0, 0
    check(isinstance(data['groups'], list), 'missing rank partition')
    for group in data['groups']:
        check(set(group) == {'lo', 'hi', 'log_floor', 'x_end', 'boxes'}
              and isinstance(group['boxes'], list), 'bad rank record')
        lo = next_rank
        exact = lo <= last_exact
        hi = lo if exact else min(stop, (1 << lo.bit_length()) - 1)
        check(lo <= stop and group['lo'] == lo and group['hi'] == hi, f'coverage at rank {lo}')
        next_rank = hi + 1
        log = log_floor(lo)
        # Test the affine inequality itself, independently of the generator's
        # breakpoint formula. Its slope was checked positive for each tail.
        def covered(x):
            return any(v * (rate * (log + x) - (hi.bit_length() + 1) * GRID) >= x + u * GRID
                       for rate, v, u in tails)

        end = group['x_end']
        check(group['log_floor'] == log and type(end) is int and end >= 0 and covered(end)
              and (end == 0 or not covered(end - 1)), f'x tail at rank {lo}')
        cursor = 0
        for box in group['boxes']:
            check(isinstance(box, list) and len(box) == 6 and all(type(n) is int for n in box),
                  'invalid box encoding')
            a, b, rounds, m0, mh, bound = box
            check(cursor == a < b <= end, f'interval gap or overlap at rank {lo}, x={cursor}')
            check(0 < m0 and 0 <= mh and m0 + mh < 5000 and (mh == 0) == exact,
                  f'invalid budgets at rank {lo}')
            check(0 < rounds <= k * (log + a) // GRID, f'invalid round count at rank {lo}')
            length = DOWN.divide(k * (log + a), GRID * rounds)
            tight_lo = lo if depth and 80 <= lo < 1024 else None
            value = failure(length, rounds, m0, mh, hi, exact, tight_lo=tight_lo)
            ratio = value * (b * LOG2_HI / GRID).exp().next_plus()
            # Demand the same serialized ceiling from the independent
            # enclosure, including the strict comparison at the far endpoint.
            check(bound - 1 < ratio * UNIT <= bound < UNIT,
                  f'unproved ratio at rank {lo}, x={cursor}, got {ratio} for {bound}/{UNIT}')
            cursor = b
            worst = max(worst, bound)
            total += 1
        check(cursor == end, f'uncovered x tail at rank {lo}')
    check(next_rank == stop + 1 and total > 0 and total == data['total_boxes']
          and worst == data['max_ratio_hi'], 'incomplete ledger or incorrect aggregate')
    return total


def main():
    if sys.flags.optimize or len(sys.argv) != 1:
        raise SystemExit('usage: python3 -I -B ci/replay_tree.py (without optimization)')
    total = 0
    for profile in PROFILES:
        ledger = read_ledger(Path(f'cert_pp_{profile}.json'))
        total += verify_ledger(ledger, profile)
    print(f'Adaptive replay passed: {len(PROFILES)} complete ledgers, {total} boxes')


if __name__ == '__main__':
    main()
