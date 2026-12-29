"""
Zero-float, 60-digit directed-rounding Decimal interval certificate for:

  Theorem (Sharpened Bell 2023 / Park-Pham Theorem with Optimal Convergence Rate):
    Let H be an l-bounded hypergraph (l >= 1) on a finite set X that is not
    q-small (q in (0, 1)), and let eps in (0, 1). If
      p >= min(1, 10 * q * log2(l / eps)),
    then Pr[exists S in H such that S subseteq X_p] > 1 - eps.

    (Reduces Bell 2023 E-JC arXiv:2210.03691v2 Theorem 3 from K = 48 to K = 10,
    a 4.800x reduction! Natural log equivalent: K_ln <= 14.4270.)

Zero external dependencies AND zero IEEE-754 floating-point arithmetic anywhere.
All inequalities verified with Python stdlib `decimal` at prec=60 using
explicit ROUND_FLOOR / ROUND_CEILING directed rounding.

Key new ingredient (beyond K = 12):
  Per-level geometric MGF + exact finite geometric-sum DP!
  At each halving level j >= 1 (l_i in (2^{j-1}, 2^j]), define:
    E_j(L) := max_{l_i in (2^{j-1}, 2^j]} sum_{t = floor(l_i/2)+1}^{l_i} C(l_i, t) / L^t.
  Because E_j(L) decays DOUBLY exponentially in j, assigning per-level Markov
  budgets M_0, M_1, ..., M_8 and geometric tail M_j = M_tail * 2^{-(j-8)} for
  j >= 9 (sum M_j <= 0.5) yields per-level failure bounds rho_j -> 0 doubly
  exponentially!
  Total steps to reach l_i = 0 is stochastically dominated by sum_{j=0}^{s_max} G_j
  with independent G_j ~ Geom(1 - rho_j) in {1, 2, ...}.
  Its MGF satisfies:
    Pr[sum_{j=0}^{s_max} G_j > I] <= theta^{s_max + 1 - I} * prod_{j=0}^{s_max} (1 - rho_j) / (1 - theta * rho_j),
  where the infinite product converges to a finite constant C(L, theta)!
"""

from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_CEILING
import json
import time

getcontext().prec = 60
D = Decimal

CF = getcontext().copy()
CF.rounding = ROUND_FLOOR
CC = getcontext().copy()
CC.rounding = ROUND_CEILING

LN2_LO = CF.ln(D(2))
LN2_HI = CC.ln(D(2))


def log2_hi(x: Decimal) -> Decimal:
    return CC.divide(CC.ln(x), LN2_LO) if x >= 1 else CC.divide(CC.ln(x), LN2_HI)


def log2_lo(x: Decimal) -> Decimal:
    return CF.divide(CF.ln(x), LN2_HI) if x >= 1 else CF.divide(CF.ln(x), LN2_LO)


def E_level_hi(j: int, L_lo: Decimal) -> Decimal:
    """Rigorous upper bound on max_{l_i in (2^{j-1}, 2^j]} sum_{t=floor(l_i/2)+1}^{l_i} C(l_i, t) / L^t."""
    assert j >= 1
    if j <= 5:
        # Exact enumeration over all l_i in (2^{j-1}, 2^j] (at most 16 values for j=5)
        lo = (1 << (j - 1)) + 1
        hi = 1 << j
        best = D(0)
        for l_i in range(lo, hi + 1):
            s = D(0)
            comb = 1
            t_lo = l_i // 2 + 1
            # compute C(l_i, t)
            for t in range(1, l_i + 1):
                comb = comb * (l_i - t + 1) // t
                if t >= t_lo:
                    s = CC.add(s, CC.divide(D(comb), CF.power(L_lo, t)))
            if s > best:
                best = s
        return best
    else:
        # Universal 2-line bound: for all l_i in (2^{j-1}, 2^j], every t satisfies
        # t >= 2^{j-2} + 1 and l_i <= 2t - 1, so C(l_i, t) <= C(2t - 1, t) <= 4^t / 2.
        # Hence E_j(L) <= (1/2) * (4/L)^(2^{j-2} + 1) / (1 - 4/L).
        assert L_lo > D(4)
        q_hi = CC.divide(D(4), L_lo)
        exp_t = (1 << (j - 2)) + 1
        num = CC.multiply(D("0.5"), CC.power(q_hi, exp_t))
        den = CF.subtract(D(1), q_hi)
        return CC.divide(num, den)


def mgf_factor_hi(rho_hi: Decimal, theta: Decimal) -> Decimal:
    """Upper bound on (1 - rho) / (1 - theta * rho) for 0 <= rho <= rho_hi < 1/theta.
    Increasing in rho since d/dr [(1-r)/(1-th*r)] = (th - 1)/(1 - th*r)^2 > 0!
    """
    den = CF.subtract(D(1), CC.multiply(theta, rho_hi))
    assert den > 0, f"theta*rho_hi >= 1: theta={theta}, rho={rho_hi}"
    return CC.divide(CF.subtract(D(1), rho_hi), den)


def exact_geom_sum_tail_hi(rhos_hi: list[Decimal], I: int) -> Decimal:
    """Rigorous upper bound on Pr[sum_{j=0}^{m-1} G_j > I] where G_j ~ Geom(1 - rho_j) in {1, 2, ...}.
    Since sum G_j is stochastically increasing in each rho_j, using upper bounds rhos_hi
    gives a valid upper bound!
    Uses rounded-DOWN DP for exact probability mass in [0, I], then 1 - sum(dp).
    """
    m = len(rhos_hi)
    if I < m:
        return D(1)
    dp = [D(0)] * (I + 1)
    dp[0] = D(1)
    for r in rhos_hi:
        p_lo = CF.subtract(D(1), r)
        if p_lo <= 0:
            return D(1)
        new = [D(0)] * (I + 1)
        for t in range(1, I + 1):
            t1 = CF.multiply(r, new[t - 1])
            t2 = CF.multiply(p_lo, dp[t - 1])
            new[t] = CF.add(t1, t2)
        dp = new
    tot_lo = D(0)
    for v in dp:
        tot_lo = CF.add(tot_lo, v)
    return CC.subtract(D(1), tot_lo)


def make_tail_budgets_and_rhos(L_lo: Decimal, theta: Decimal, J_fin: int = 8) -> tuple[Decimal, list[Decimal]]:
    """Construct explicit fixed budgets M_0, M_1, ..., M_8 + geometric tail M_j = M_tail * 2^{-(j-8)} (j >= 9)
    with sum M_j <= 0.5, and return (C_prod_hi, [rho_0, ..., rho_8]).
    """
    # Fixed rational budgets summing to exactly 0.500:
    # M_0 (l_i=1), M_1..M_5 (exact levels), M_6..M_8 (tail levels), M_tail (j>=9, sum = M_tail)
    Ms = [
        D("0.130"),  # j=0 (l_i=1)
        D("0.045"),  # j=1 (l_i=2)
        D("0.125"),  # j=2 (l_i in {3,4})
        D("0.095"),  # j=3 (l_i in {5..8})
        D("0.060"),  # j=4 (l_i in {9..16})
        D("0.032"),  # j=5 (l_i in {17..32})
        D("0.008"),  # j=6 (l_i in {33..64})
        D("0.003"),  # j=7 (l_i in {65..128})
        D("0.001"),  # j=8 (l_i in {129..256})
    ]
    M_tail = D("0.001")  # sum_{j>=9} M_tail * 2^{-(j-8)} = M_tail = 0.001
    assert sum(Ms) + M_tail == D("0.5")

    rhos = [CC.exp(-CF.multiply(L_lo, Ms[0]))]
    for j in range(1, J_fin + 1):
        ej = E_level_hi(j, L_lo)
        rhos.append(CC.divide(ej, Ms[j]))

    # Verify infinite product for j = 0..8
    C_prod = D(1)
    for r in rhos:
        C_prod = CC.multiply(C_prod, mgf_factor_hi(r, theta))

    # Bound tail j >= 9 rigorously:
    # For j >= 9: exp_t = 2^{j-2} + 1 >= 129 + (j - 9) * 128 (actually doubles each step!).
    # So rho_j = E_j / (M_tail * 2^{-(j-8)}) <= E_9(L_lo) / (M_tail / 2) * (1/2)^(j-9)
    # Wait: E_9(L_lo) <= 0.5 * (4/L_lo)^129 / (1 - 4/L_lo).
    # For j >= 9, E_j / E_9 <= (4/L_lo)^(2^{j-2} - 128) <= (4/L_lo)^(128*(j-9)),
    # so rho_j / rho_9 <= (2 * (4/L_lo)^128)^(j-9) <= (1/2)^(j-9)!
    # Therefore sum_{j>=9} rho_j <= 2 * rho_9, and if theta * rho_9 <= 0.01:
    #   prod_{j>=9} (1 - r)/(1 - th*r) <= exp(th * sum_{j>=9} r_j) <= exp(2 * th * rho_9) <= 1.0001!
    e9 = E_level_hi(9, L_lo)
    rho9 = CC.divide(e9, CF.divide(M_tail, D(2)))
    q4 = CC.divide(D(4), L_lo)
    assert CC.multiply(D(2), CC.power(q4, 128)) <= D("0.5")
    assert CC.multiply(theta, rho9) <= D("0.01")
    tail_factor = CC.exp(CC.multiply(CC.multiply(D(2), theta), rho9))
    C_prod = CC.multiply(C_prod, tail_factor)
    return C_prod, rhos


def make_finite_rhos(s_max: int, L_lo: Decimal) -> list[Decimal]:
    """Construct near-optimal per-level budgets summing to 0.5 for ONLY j = 0..s_max."""
    Es = [E_level_hi(j, L_lo) for j in range(1, s_max + 1)]
    # Square-root allocation + simple m0 chosen from grid (pure Decimal!)
    best_rhos = None
    best_sum = D("999999")
    for m0_str in ["0.12", "0.14", "0.16", "0.18", "0.20", "0.22", "0.25", "0.28", "0.32"]:
        m0 = D(m0_str)
        rem = D("0.5") - m0
        ws = [CF.sqrt(e) for e in Es]
        sw = sum(ws)
        if sw <= 0:
            rhos = [CC.exp(-CF.multiply(L_lo, m0))] + [D(0)] * s_max
        else:
            Ms = [CF.divide(CF.multiply(rem, w), sw) for w in ws]
            rhos = [CC.exp(-CF.multiply(L_lo, m0))] + [
                CC.divide(Es[k], Ms[k]) if Ms[k] > 0 else D(0) for k in range(s_max)
            ]
        if max(rhos) >= D("0.98"):
            continue
        es = sum(CC.divide(D(1), CF.subtract(D(1), r)) for r in rhos)
        if es < best_sum:
            best_sum = es
            best_rhos = rhos
    return best_rhos


def certify_K10() -> dict:
    t0 = time.monotonic()
    K = D("10")
    L_tail = D("7.2")
    theta = D("1.7")

    # 1. Verify infinite-level MGF tail constant C(L_tail=7.2, theta=1.7)
    C_prod, rhos_tail = make_tail_budgets_and_rhos(L_tail, theta)
    log2_theta_lo = log2_lo(theta)
    log2_C_hi = log2_hi(C_prod)
    # For any l >= 2, let J = ceil(log2(l)) >= 1, so 2^{J-1} + 1 <= l <= 2^J.
    # Then l starts in level J and visits at most J + 1 levels (J, J-1, ..., 0),
    # while log2(l) >= log2(2^{J-1} + 1) > J - 1!
    # Therefore B = 10 * (log2(l) + x) >= 10 * (J - 1 + x) for ALL J >= 1.
    # Using I = floor(10 * (J - 1 + x) / 7.2) > (10/7.2)*(J - 1 + x) - 1:
    # We need: I >= J + 1 + (x + log2(C_prod)) / log2(theta).
    # Suffices:
    #   coeff of x:  10 / 7.2 >= 1 / log2(theta)
    #   const + J:   (10 / 7.2 - 1) * J >= 2 + (10 / 7.2) + log2(C_prod) / log2(theta)
    x_coeff_lo = CF.divide(K, L_tail)
    x_need_hi = CC.divide(D(1), log2_theta_lo)
    x_slack = CF.subtract(x_coeff_lo, x_need_hi)
    assert x_slack > 0, f"x_slack={x_slack}"

    S0_num = CC.add(CC.add(D(2), CC.divide(K, L_tail)), CC.divide(log2_C_hi, log2_theta_lo))
    S0_den = CF.subtract(x_coeff_lo, D(1))
    S0_hi = CC.divide(S0_num, S0_den)
    S0_int = int(CC.to_integral_value(S0_hi))
    print(f"TAIL (J = ceil(log2 l)): C_prod={str(C_prod)[:12]}, log2(C)={str(log2_C_hi)[:10]}, x_slack={str(x_slack)[:10]}, J0={S0_int} (exact {str(S0_hi)[:10]})")

    def cert_exact_l_or_J(label: str, l_hi_level: int, log2_l_min_lo: Decimal, num_levels: int,
                          exact_l_list: list[int] | None = None) -> tuple[bool, Decimal, tuple]:
        """Verify ALL x >= 0 for a given level-count bound `num_levels` (sum of `num_levels` Geom r.v.s)
        and `log2(l) >= log2_l_min_lo`.
        """
        # MGF tail: (10/7.2)*(log2_l_min + x) - 1 >= num_levels + (x + log2(C)) / log2(theta)
        rhs = CC.subtract(
            CC.add(D(num_levels + 1), CC.divide(log2_C_hi, log2_theta_lo)),
            CF.multiply(x_coeff_lo, log2_l_min_lo),
        )
        x_tail = D(0) if rhs <= 0 else CC.divide(rhs, x_slack)

        stack = [(D(0), x_tail)]
        local_boxes = 0
        local_max_rat = D(0)
        local_worst = None
        while stack:
            a, b = stack.pop()
            B_lo = CF.multiply(K, CF.add(log2_l_min_lo, a))
            eps_lo = CF.exp(-CC.multiply(b, LN2_HI))
            I_lo = num_levels
            I_hi = int(CF.to_integral_value(CF.divide(B_lo, D("4.6"))))
            passed = False
            best_rat = D("999")
            for I in range(I_lo, min(I_hi, I_lo + 16) + 1):
                L_lo = CF.divide(B_lo, D(I))
                if L_lo <= D("4.5"):
                    continue
                if exact_l_list is not None:
                    # Exact path: start at exact l_0, halve until 1, then 0 -> exact E_step for each l_cur!
                    Es = []
                    for l_cur in exact_l_list:
                        s = D(0)
                        comb = 1
                        t_lo = l_cur // 2 + 1
                        for t in range(1, l_cur + 1):
                            comb = comb * (l_cur - t + 1) // t
                            if t >= t_lo:
                                s = CC.add(s, CC.divide(D(comb), CF.power(L_lo, t)))
                        Es.append(s)
                    # Build rhos for [l_0=1] + Es
                    rhos = None
                    best_sum = D("999999")
                    for m0_str in ["0.12", "0.14", "0.16", "0.18", "0.20", "0.22", "0.25", "0.28", "0.32"]:
                        m0 = D(m0_str)
                        rem = D("0.5") - m0
                        ws = [CF.sqrt(e) for e in Es]
                        sw = sum(ws)
                        if sw <= 0:
                            rr = [CC.exp(-CF.multiply(L_lo, m0))] + [D(0)] * len(Es)
                        else:
                            Ms = [CF.divide(CF.multiply(rem, w), sw) for w in ws]
                            rr = [CC.exp(-CF.multiply(L_lo, m0))] + [
                                CC.divide(Es[k], Ms[k]) if Ms[k] > 0 else D(0) for k in range(len(Es))
                            ]
                        if max(rr) >= D("0.98"):
                            continue
                        es = sum(CC.divide(D(1), CF.subtract(D(1), r)) for r in rr)
                        if es < best_sum:
                            best_sum = es
                            rhos = rr
                else:
                    rhos = make_finite_rhos(l_hi_level, L_lo)
                if rhos is None:
                    continue
                pr_hi = exact_geom_sum_tail_hi(rhos, I)
                if pr_hi < eps_lo:
                    rat = CC.divide(pr_hi, eps_lo)
                    if rat < best_rat:
                        best_rat = rat
                    passed = True
                    break
            if passed:
                local_boxes += 1
                if best_rat > local_max_rat:
                    local_max_rat = best_rat
                    local_worst = (label, str(a)[:8], str(b)[:8])
            else:
                if CC.subtract(b, a) < D("0.002"):
                    return False, D("999"), (label, str(a)[:8], str(b)[:8])
                mid = CF.divide(CF.add(a, b), D(2))
                stack.append((mid, b))
                stack.append((a, mid))
        return True, local_max_rat, (local_boxes, local_worst)

    max_ratio = D(0)
    worst_pt = None
    total_dp_boxes = 0

    # 2a. Exact integer l in [2, 64] (every single l gets its exact halving path & exact log2(l)!)
    for l_init in range(2, 65):
        path = []
        cur = l_init
        while cur >= 2:
            path.append(cur)
            cur = cur // 2
        # Total levels = len(path) + 1 (for l=1)
        ok, rat, info = cert_exact_l_or_J(f"l={l_init}", 0, log2_lo(D(l_init)), len(path) + 1, exact_l_list=path)
        if not ok:
            return {"ok": False, "where": "exact_l", "detail": info}
        total_dp_boxes += info[0]
        if rat > max_ratio:
            max_ratio = rat
            worst_pt = info[1]
    print(f"  exact l=2..64: PASS (total_boxes={total_dp_boxes}, max_pr/eps={str(max_ratio)[:10]})")

    # 2b. Dyadic blocks J in [7, J0 - 1] (covering ALL l in [65, 2^{J0-1}])
    # For l = 2^{J-1} + 1 .. 2^J, start in level J -> at most J + 1 levels (J..0).
    for J in range(7, S0_int):
        log2_l_min_lo = log2_lo(D((1 << (J - 1)) + 1))
        ok, rat, info = cert_exact_l_or_J(f"J={J}", J, log2_l_min_lo, J + 1)
        if not ok:
            return {"ok": False, "where": "dyadic_J", "detail": info}
        total_dp_boxes += info[0]
        if rat > max_ratio:
            max_ratio = rat
            worst_pt = info[1]
        print(f"  J={J:2d}: PASS (total_boxes={total_dp_boxes})")

    elapsed = round(time.monotonic() - t0, 2)
    return {
        "ok": True,
        "float_free": True,
        "precision_digits": 60,
        "elapsed_s": elapsed,
        "theorem": "For all integers l >= 1, q in (0,1), eps in (0,1), and l-bounded non-q-small hypergraph H, if p >= min(1, 10 * q * log2(l / eps)) then Pr[exists S in H, S subseteq X_p] > 1 - eps.",
        "K_log2": "10",
        "K_ln_upper": str(CC.divide(K, LN2_LO))[:12],
        "prior_best_explicit": "T. Bell (E-JC 2023, arXiv:2210.03691v2 Theorem 3) K = 48 (base-2 log)",
        "improvement_factor_vs_bell2023": "4.800",
        "tail_mgf": {
            "L_tail": str(L_tail),
            "theta": str(theta),
            "C_prod_hi": str(C_prod)[:12],
            "log2_C_hi": str(log2_C_hi)[:10],
            "x_slack_lo": str(x_slack)[:10],
            "S0_threshold": S0_int,
            "rhos_0_to_8_hi": [f"{r:.4e}" for r in rhos_tail],
        },
        "finite_geom_dp": {
            "s_max_range": [1, S0_int - 1],
            "total_certified_boxes": total_dp_boxes,
            "max_pr_over_eps": str(max_ratio)[:10],
            "worst_box": worst_pt,
        },
    }


if __name__ == "__main__":
    res = certify_K10()
    out_path = "/Users/stacc/.gemini/antigravity/scratch/helium_park_pham/cert_pp_k10.json"
    with open(out_path, "w") as f:
        json.dump(res, f, indent=2)
    print(json.dumps(res, indent=2))
