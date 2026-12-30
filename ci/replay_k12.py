"""Independent K=12 replay by exact Bernoulli convolution, with no generator import."""
from fractions import Fraction as Q
import json
from pathlib import Path
import sys


def check(test, label):
    if not test:
        raise ValueError(label)


def exp12(x):
    # Horner evaluation of the Taylor polynomial through degree 12.
    y = Q(1)
    for k in range(12, 0, -1):
        y = 1 + x * y / k
    return y


def check_rates():
    # Bracket ln 2 by exponentiating. At x in [0,1] the omitted
    # terms sum to at most (1/13!) * (14/13).
    lo, hi = Q(693147, 10**6), Q(700000, 10**6)
    check(exp12(lo) + Q(14, 13 * 6227020800) < 2 < exp12(hi), "log bracket")
    check(8 * hi < 6 and lo * Q("17.3124") > 12, "log constants")

    # At negative arguments the even Taylor polynomial bounds exp above.
    small = Q(3013, 10000)
    check(Q(3, 36) + Q(1, 216) < Q(3, 10) * small, "small loss budget")
    check(exp12(Q(-6, 5)) < small, "small singleton")
    fail = Q(51181831, 100000000)
    eps = Q(5452, 10000)
    check(2 * small - small**2 == fail < eps and eps**8 < Q(1, 128), "two rounds")

    # Rearrange the desired strict loss bound and square the positive RHS.
    rho = Q(147, 500)
    rhs = 1 + 2 * (Q(2, 15) + rho * Q(336, 1000))
    check(rhs > 0 and Q(7, 15) * rhs**2 > 1, "uniform loss budget")
    check(exp12(Q(-123, 100)) < rho, "uniform singleton")
    step = 32 * ((1 + rho) / 2)**8
    check(step < 1 and 32 * step**199 < 1, "infinite tail")


def replay(data):
    check_rates()
    # Reconstruct all masses, including terms beyond each requested CDF.
    masses = [1]
    rows, empty = [], []
    active = 0
    peak, worst = 0, None
    for i in range(1, 199):
        masses = [147 * a + 353 * b for a, b in zip(masses + [0], [0] + masses)]
        check(len(masses) == i + 1 and sum(masses) == 500**i, f"round {i} mass")
        if i < 3:
            continue
        den, cdf, cells = 500**(8*i), masses[0], []
        for s in range(1, i+1):
            x8 = 5*i + 5 - 8*s
            if x8 < 0:
                break
            cdf += masses[s]
            value = cdf**8 * 2**x8
            check(value < den, f"I={i} s={s} CDF")
            upper = -((-10**12 * value) // den)
            cells.append(upper)
            if x8 == 0:
                empty.append([i, s])
            else:
                active += 1
                if upper > peak:
                    peak, worst = upper, [i, s]
        rows.append([i, cells])
    check(active == 12324 and empty == [[8*k-1, 5*k] for k in range(1, 25)], "coverage")
    check(worst == [3, 2] and peak == 498056467434, "finite margin")

    expected = {
        "K_log2": 12, "K_ln_upper": "17.3124", "ok": True,
        "case0_l1": {"exp_lo": 8}, "ln2_millionths": [693147, 700000],
        "spec": [12, 6000, 200, 3013, 10000, 7500, 164, 294, 1000, 199, 5, 8],
        "subcase_1a_I2": {"eps_lo": [5452, 10000], "rho_hi": [3013, 10000],
                          "pr_fail_hi": [51181831, 100000000]},
        "subcase_1b_finite": {
            "I_range": [3, 198], "active": active, "empty_I_s": empty,
            "pairs_verified": 12348, "ratio8_scale": 10**12,
            "rows_I_ratio8_hi_scaled": rows, "max_active_ratio8_hi_scaled": peak,
            "worst_I_s": worst,
        },
        "subcase_1b_tail": {"I_min": 199, "mgf_ratio": [1294, 2000]},
    }
    # Canonical byte equality rejects duplicate keys, altered types, trailing
    # records, omitted rows, and every changed cell or summary field.
    raw = json.dumps(expected, sort_keys=True, separators=(",", ":")).encode() + b"\n"
    check(data == raw, "K12 certificate differs from the complete independent replay")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit("usage: python3 -I -B ci/replay_k12.py")
    replay(Path("cert_pp_k12.json").read_bytes())
    print("K12 PASS singleton I2 finite=12324 empty=24 tail=199")
