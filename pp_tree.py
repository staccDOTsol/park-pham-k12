"""Generate adaptive Park–Pham ledgers using integer enclosures.

See COVERAGE.md for the reduction, scale conventions and infinite tails.
This module never reads a stored certificate or opens an output file.
"""
from decimal import Context, Decimal, ROUND_CEILING
from fractions import Fraction as F
from math import isqrt, ceil
import json
import sys

if not __debug__:
    raise SystemExit("optimized Python is not supported")

GRID = 1 << 16
RATE_BITS = 96
R = 1 << RATE_BITS
BOUND = 10**9
PROFILES = {"k7_fulltree_exact": (7, 79), "k7_tree": (7, 265),
            "k8_tree": (8, 128), "k8_fulltree": (8, 64),
            "k9": (9, 128), "k10": (10, 64)}
SPEC = {
    7: [7, 5800, 1800, 140, 4, 2630, 43, 11, 13, 19, 4, 356],
    8: [8, 5900, 1700, 140, 2, 941, 22, 13, 17, 13, 4, 358],
    9: [9, 7000, 1800, 112, 1, 2833, 32, 11, 13, 29, 6, 55, 149, 98, 54, 20, 8, 2, 1],
    10: [10, 7200, 1700, 130, 1, 1819, 23, 19, 25, 21, 5, 45, 125, 95, 60, 32, 8, 3, 1],
}
# Same product as SPEC[7]. Here J counts positive ranks including the
# singleton, so the threshold needs just one extra round for flooring.
DEPTH_SPEC = [*SPEC[7][:6], 38, *SPEC[7][7:]]
X_SPEC = [7, 7500, 2600, 190, 2, 799, 0, 11, 8, 3, 1, 308]
LN_BOUNDS = {7: "10.0989", 8: "11.5416", 9: "12.9843", 10: "14.4270"}


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def up(n, d):
    return -(-n // d)


def log_floor(n):
    # Extract binary digits by squaring a lower bound on the significand.
    e = n.bit_length() - 1
    w = (n * R) >> e
    for _ in range(16):
        w = w * w // R
        e *= 2
        if w >= 2 * R:
            e += 1
            w //= 2
    return e


def roots():
    w = R // 2
    result = []
    for bit in range(15, -1, -1):
        w = isqrt(w * R)
        result.append((1 << bit, w))
    return result


ROOTS = roots()


def eps_mantissa(b):
    # Floor enclosure of R * 2^(-fractional_part(b/GRID)).
    p = R
    for mask, w in ROOTS:
        if b & mask:
            p = p * w // R
    return p


def singleton(num, den):
    # Reciprocal of a lower Taylor sum for exp(num/den).
    s = t = R
    for j in range(1, 41):
        t = t * num // (den * j)
        s += t
        if not t:
            break
    return up(R * R, s)


def losses(n, num, den):
    """Upper E_i in units R^-2 for L=num/den by Pascal's recurrence.

    On extending 2h to 2h+1, add the entering boundary term
    C(2h,h) / L^(h+1). On extending 2h+1 to 2h+2, subtract
    C(2h+1,h+1) / L^(h+1). Track that term in both directions.
    """
    p = R * R
    e = up(p*den*den, num*num)
    result = [0, 0, e]
    bot, top = p * den // num, up(p * den, num)
    for i in range(2, n):
        e += up(e * den, num)
        if i % 2:
            bot = bot * (2*i) // (i+1)
            top = up(top * (2*i), i+1)
            e -= bot
        else:
            bot = bot * (2*den) // num
            top = up(top * (2*den), num)
            e += top
        result.append(e)
    return result


def envelope(j, num, den):
    """For ranks >= 2^j, first t >= 2^(j-1)+1. Return R^2 times E, up."""
    check(num > 4*den and j >= 1, "invalid geometric envelope")
    p = R * R
    z = up(p * 4*den, num)
    for _ in range(j-1):
        z = up(z*z, p)
    return up(z * 2*den, num - 4*den)


def split_loss(e):
    """Enclose R*E^0.58 and R*E^0.42 for E=e/R^2 using integer powers."""
    # Decimal proposes a ceiling only. Check the bracket exactly before
    # using its lower endpoint to divide the loss by the path weight.
    ctx = Context(prec=40, rounding=ROUND_CEILING)
    estimate = ctx.multiply(R, ctx.power(ctx.divide(e, R*R), Decimal("0.58")))
    w = int(ctx.to_integral_value(estimate))
    check(w > 1 and (w-1)**50 * R**8 < e**29 <= w**50 * R**8, "power bracket")
    return w, up(e, w-1)


def weights(es, exact, *, power_split=False):
    """Return the retry costs E^(1-alpha) and the path norm for E^alpha."""
    if power_split:
        pairs = [(0, 0), (0, 0)] + [split_loss(e) for e in es[2:]]
        ws, costs = zip(*pairs)
    else:
        ws = costs = [0, 0] + [isqrt(e - 1) + 1 for e in es[2:]]
    prefix = [0, 0]
    for i in range(2, len(ws)):
        path = ws[i] + prefix[i//2]
        prefix.append(max(prefix[-1], path))
    return costs, path if exact else prefix[-1]


def tail(row):
    k = row[0]
    _, L, th, m0, mh, cap, j0, vn, vd, un, ud, *budgets = row
    v, u, c = F(vn, vd), F(un, ud), F(1000*k, L)
    check(m0 + mh + sum(budgets) == 500, "tail budget")
    check(F(th, 1000)**vd > 2**vn and F(cap, 100)**ud < 2**un, "tail logs")
    offset = 1 if row == DEPTH_SPEC else 2
    check(c > 1/v and (row == X_SPEC or (c-1)*j0 >= offset + c + u/v), "tail threshold")
    # ln 2 = 2 atanh(1/3), truncate below.
    ln_lo = sum(F(2, (2*i+1)*3**(2*i+1)) for i in range(10))
    check(F(LN_BOUNDS[k])*ln_lo >= k and k > 2, "log units or singleton")

    def factor(r):
        check(0 <= r and th*r < 1000*R, "MGF denominator")
        return F(1000*(R-r), 1000*R-th*r)

    r0 = singleton(L*m0, 10**6)
    es = losses(64, L, 1000)
    if k <= 8:
        ws, s = weights(es, False)
        dp = [F(1), factor(r0)]
        for i in range(2, 65):
            rate = up(ws[i]*s*1000, R*budgets[0])
            dp.append(factor(rate) * max(dp[:i//2+1]))
        prod = max(dp)
        first = 6
    else:
        prod = factor(r0)
        for j, m in enumerate(budgets, 1):
            e = (max(es[(1 << (j-1))+1:(1 << j)+1]) if j <= 6
                 else envelope(j-1, L, 1000))
            prod *= factor(up(e*1000, R*m))
        first = 8
    check(4 * F(4000, L)**(1 << (first-1)) <= 1, "tail contraction")
    rho = F(envelope(first, L, 1000)*2000, R*R*mh)
    x = 2 * F(th, 1000) * rho
    check(x < 1, "infinite product")
    prod /= 1-x
    hi = ceil(prod*BOUND)
    check(hi * 100 <= cap * BOUND, "product cap")
    return {"spec": row, "C_hi": hi}, c, u, v


def step(prev, r, one):
    # A(t) = ceil(r*A(t-1)+(1-r)*B(t-1)), computed with a single shift.
    a = one
    out = [a]
    for b in prev[:-1]:
        check(b <= a, "retry bound below progress bound")
        a = b - ((b-a)*r >> RATE_BITS)
        out.append(a)
    return out


def failure(costs, s, highs, r0, rem, rounds, exact, one):
    """Upper failure table. Prefix maxima are taken separately at EVERY t."""
    denom = rem * R
    rates = [up(cost*s*10000, denom) for cost in costs]
    n = len(costs)-1
    last = n//2 if exact else n
    if max(rates[:last+1] + [rates[n], r0] + highs) >= R:
        return one
    prefix = [[0]*(rounds+1)]
    prefix.append(step(prefix[0], r0, one))
    for i in range(2, last+1):
        a = step(prefix[i//2], rates[i], one)
        prefix.append([x if x > y else y for x, y in zip(a, prefix[-1])])
    if exact:
        return step(prefix[last], rates[n], one)[-1]
    row = prefix[-1]
    for r in highs:
        row = step(row, r, one)
    return row[-1]


def witness(k, lo, hi, exact, log, a, *, tight_high=False, wide_only=False):
    num = k*(log+a)
    d = hi.bit_length()
    bits = a//GRID + 112
    one = 1 << bits
    limit = (eps_mantissa(a) << (bits-a//GRID)) // R
    # Seek a sufficient budget split. An exhausted search is a hard failure.
    best = limit
    found = None
    # Aim for L near 6. Test a short list near the
    # proposed round count, then try every candidate if still unresolved.
    mid = max(d, (num*10 + 30*GRID)//(60*GRID))
    candidates = sorted(range(d, num//(3*GRID)+1), key=lambda i: abs(i-mid))
    passes = [
        (candidates[:3], (1500, 1700, 1300), (20, 5)),
        (candidates, (1400, 1200, 1600, 1000, 1800, 1300, 1500, 1700, 2000, 2200, 800, 2400),
         (5, 20, 100, 250, 1, 500)),
    ]
    for counts, reserves, budgets in passes[1 if wide_only else 0:]:
        for rounds in counts:
            den = GRID*rounds
            if not exact and num <= 4*den:
                continue
            if tight_high:
                # Only the initial block may start above a power of two.
                # Lower blocks must admit every child, including rank 64.
                es = losses(min(hi, 511), num, den)
                high = []
                for j in range(6, d):
                    start = lo if j == d-1 else 1 << j
                    high.append(max(es[start:1 << (j+1)]) if j < 9 else envelope(j, num, den))
                es = es[:64]
            else:
                high = [] if exact else [envelope(j, num, den) for j in range(6, d)]
                es = losses(hi if exact else 63, num, den)
            costs, s = weights(es, exact, power_split=tight_high)
            for mh in ([0] if exact else budgets):
                highs = [up((e*10000) << (j+1), R*mh) for j, e in enumerate(high)]
                if any(r >= R for r in highs):
                    continue
                for m0 in reserves:
                    r0 = singleton(num*m0, den*10000)
                    f = failure(costs, s, highs, r0, 5000-m0-mh, rounds, exact, one)
                    if f < best:
                        best = f
                        found = (rounds, m0, mh)
                    if 2*best < limit:
                        return best, bits, found
        if 100*best < 99*limit:
            break
    check(found is not None, f"unresolved K={k}, l={lo}..{hi}, x={a}/{GRID}")
    return best, bits, found


def group(k, lo, hi, exact, tails, *, tight_high=False):
    log = log_floor(lo)
    end = max(0, min(ceil(((hi.bit_length()+1+u/v)*GRID-c*log)/(c-1/v))
                     for _, c, u, v in tails))
    boxes = []
    a = 0
    while a < end:
        f, bits, (rounds, m0, mh) = witness(k, lo, hi, exact, log, a, tight_high=tight_high)

        def ratio(b):
            return up((f*BOUND*R) << (b//GRID), eps_mantissa(b) << bits)

        # Binary search is only a proposal. Verify the actual endpoint.
        target = 999000000 if ratio(a+1) <= 999000000 else BOUND-1
        b, high = a, end+1
        while high-b > 1:
            mid = (b+high)//2
            if ratio(mid) <= target:
                b = mid
            else:
                high = mid
        r = ratio(b)
        check(a < b <= end and r < BOUND, f"no strict width at {lo}, {a}")
        boxes.append([a, b, rounds, m0, mh, r])
        a = b
    return {"lo": lo, "hi": hi, "log_floor": log, "x_end": end, "boxes": boxes}


def generate(profile):
    k, last = PROFILES[profile]
    depth = profile == "k7_fulltree_exact"
    row = DEPTH_SPEC if depth else SPEC[k]
    tails = tail(row), tail(X_SPEC)
    j0 = row[6]
    groups = []
    lo = 2
    stop = (1 << (j0-1)) - int(depth)
    while lo <= stop:
        hi = lo if lo <= last else min(stop, (1 << lo.bit_length())-1)
        groups.append(group(k, lo, hi, lo <= last, tails,
                            tight_high=depth and lo > last and hi.bit_length() <= 10))
        lo = hi+1
    ratios = [box[-1] for g in groups for box in g["boxes"]]
    check(ratios and max(ratios) < BOUND and lo == stop+1, "incomplete coverage")
    return {"K": k, "profile": profile, "ok": True, "K_ln_upper": LN_BOUNDS[k],
            "J0": j0, "tail": tails[0][0], "x_tail": tails[1][0], "groups": groups,
            "total_boxes": len(ratios), "max_ratio_hi": max(ratios)}


def main(profile):
    if len(sys.argv) != 1:
        raise SystemExit("no arguments expected")
    print(json.dumps(generate(profile), indent=2, sort_keys=True))
