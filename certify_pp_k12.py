"""Generate the K=12 numerical certificate on stdout, with exact integers.

See REPORT.md for the reduction. Every (I,s) cell uses the same retry bound
294/1000 as ParkPhamK12.finite_cdf, even at the 24 empty x intervals.
"""
from fractions import Fraction as F
import json
from math import comb, factorial
import sys


def require(test, message):
    if not test:
        raise ValueError(message)


def exp_lower(x, degree):
    return sum(x ** j / factorial(j) for j in range(degree + 1))


def certify_K12():
    # 2 atanh(1/3) = ln 2. The ratio of consecutive terms is < 1/9.
    partial = sum(F(2, (2*j+1) * 3**(2*j+1)) for j in range(6))
    remainder = F(2, 13 * 3**13) * F(9, 8)
    lo, hi = F(693147, 10**6), F(7, 10)
    require(lo < partial < partial + remainder < hi, "ln 2 enclosure")
    require(6 / hi > 8 and 12 / lo < F("17.3124"), "singleton or log conversion")

    # I=2 has maximum initial rank 3. At most one non-singleton step
    # succeeds before the singleton, no matter which legal child is chosen.
    small = F(3013, 10000)
    loss = F(comb(3, 2), 6**2) + F(comb(3, 3), 6**3)
    require(loss == F(19, 216) and loss < small * (F(1, 2) - F(1, 5)), "I=2 loss")
    require(small * exp_lower(6 * F(1, 5), 7) > 1, "I=2 singleton")
    fail = 1 - (1 - small)**2
    eps = F(5452, 10000)
    require(fail < eps and 2**7 * eps**8 < 1, "I=2 CDF")

    # All I >= 3. Only square positive quantities when bounding S_2.
    L, reserve, rho = F(15, 2), F(164, 1000), F(294, 1000)
    root_hi = F(1464, 1000)
    require(0 < 1 / (1 - 4 / L) < root_hi**2, "square root")
    loss = (root_hi - 1) / 2 - 1 / L
    require(loss < rho * (F(1, 2) - reserve), "uniform loss")
    require(rho * exp_lower(L * reserve, 5) > 1, "uniform singleton")

    # One step and the base of the geometric tail proved in ParkPhamK12.
    require(2**5 * 1294**8 < 2000**8, "tail step")
    require(2**1000 * 1294**1592 < 2000**1592, "tail base 199")

    # Row i, column s (origin 1) gives an upward enclosure for
    # 10^12 * CDF(i,s)^8 * 2^(5(i+1)-8s). The sign test is exact.
    rows = []
    empty = []
    active = 0
    peak, worst = 0, None
    scale = 10**12
    for i in range(3, 199):
        acc, den = 294**i, 1000**(8*i)
        cells = []
        for s in range(1, 5 * (i + 1) // 8 + 1):
            acc += comb(i, s) * 706**s * 294**(i-s)
            z = 5 * (i + 1) - 8 * s
            num = acc**8 << z
            require(0 < num < den, f"CDF failed at I={i}, s={s}")
            upper = (num * scale + den - 1) // den
            cells.append(upper)
            if z == 0:
                empty.append([i, s])
            else:
                active += 1
                if upper > peak:
                    peak, worst = upper, [i, s]
        rows.append([i, cells])
    require((active, len(empty)) == (12324, 24) and 0 < peak < scale, "finite coverage")
    return {
        "ok": True, "K_log2": 12, "K_ln_upper": "17.3124",
        "spec": [12, 6000, 200, 3013, 10000, 7500, 164, 294, 1000, 199, 5, 8],
        "ln2_millionths": [693147, 700000],
        "case0_l1": {"exp_lo": 8},
        "subcase_1a_I2": {"rho_hi": [3013, 10000], "eps_lo": [5452, 10000],
                          "pr_fail_hi": [fail.numerator, fail.denominator]},
        "subcase_1b_tail": {"I_min": 199, "mgf_ratio": [1294, 2000]},
        "subcase_1b_finite": {
            "I_range": [3, 198], "pairs_verified": active + len(empty),
            "active": active, "empty_I_s": empty,
            "ratio8_scale": scale, "max_active_ratio8_hi_scaled": peak,
            "worst_I_s": worst, "rows_I_ratio8_hi_scaled": rows,
        },
    }


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 1:
        raise SystemExit("usage: python3 -I -B certify_pp_k12.py")
    print(json.dumps(certify_K12(), sort_keys=True, separators=(",", ":")))
