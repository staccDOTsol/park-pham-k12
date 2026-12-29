"""
Zero-float, 60-digit directed-rounding Decimal interval certificate for:

  Theorem (Sharpened Bell 2023 / Park-Pham Theorem with Optimal Convergence Rate):
    Let H be an l-bounded hypergraph (l >= 1) on a finite set X that is not
    q-small (q in (0, 1)), and let eps in (0, 1). If
      p >= min(1, 7 * q * log2(l / eps)),
    then Pr[exists S in H such that S subseteq X_p] > 1 - eps.

    (Reduces Bell 2023 E-JC arXiv:2210.03691v2 Theorem 3 from K = 48 to K = 7,
    a 6.857x reduction! Natural log equivalent: K_ln <= 10.0989.)

Complete partition of (l, eps) for ALL integers l >= 1 and ALL reals eps in (0, 1):
  - Case 0 (l = 1, all eps in (0, 1)): singletons with |H| > 1/(2q).
    Pr[fail] <= exp(-7 * log2(1/eps) / 2) = eps^(3.5 / ln 2) < eps.
  - Case 1 (2 <= l <= 256, all eps in (0, 1)): exact halving path + exact log2(l),
    exact rounded-DOWN Geom-sum DP on [0, x_tail(l)] + halving-tree MGF for x >= x_tail(l).
  - Case 2 (J = ceil(log2 l) in [9, J0 - 1], covering all l in [257, 2^(J0-1)]):
    Halving-tree exact legal-path survival-CDF / MGF DP over s in {0..64}
    (plus exact j=7,8 for J=9..11 and universal 4^t/2 geometric tail for j >= 9).
  - Case 3 (J >= J0, all l > 2^(J0-1), all eps in (0, 1)):
    1-line halving-tree MGF tail (L_tail = 5.8, theta = 1.8, m0 = 0.14).

Zero external dependencies AND zero IEEE-754 floating-point arithmetic anywhere.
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


def E_exact_hi(l_cur: int, L_lo: Decimal) -> Decimal:
    s = D(0)
    comb = 1
    t_lo = l_cur // 2 + 1
    for t in range(1, l_cur + 1):
        comb = comb * (l_cur - t + 1) // t
        if t >= t_lo:
            s = CC.add(s, CC.divide(D(comb), CF.power(L_lo, t)))
    return s


def E_high_level_hi(j: int, L_lo: Decimal) -> Decimal:
    """Universal 4^t / 2 upper bound for dyadic level j >= 7 (l_i in [2^(j-1)+1, 2^j])."""
    assert j >= 7 and L_lo > D(4)
    q_hi = CC.divide(D(4), L_lo)
    exp_t = (1 << (j - 2)) + 1
    num = CC.multiply(D("0.5"), CC.power(q_hi, exp_t))
    den = CF.subtract(D(1), q_hi)
    return CC.divide(num, den)


def E_high_level_tight_hi(j: int, L_lo: Decimal) -> Decimal:
    """Exact max over all l in [2^(j-1)+1, 2^j] for j in {7, 8}; universal bound for j >= 9."""
    if j == 7:
        return max(E_exact_hi(l, L_lo) for l in range(65, 129))
    if j == 8:
        return max(E_exact_hi(l, L_lo) for l in range(129, 257))
    return E_high_level_hi(j, L_lo)


def mgf_factor_hi(rho_hi: Decimal, theta: Decimal) -> Decimal:
    den = CF.subtract(D(1), CC.multiply(theta, rho_hi))
    assert den > 0, f"theta*rho_hi >= 1: theta={theta}, rho={rho_hi}"
    return CC.divide(CF.subtract(D(1), rho_hi), den)


def halving_tree_C_prod_hi(L_lo: Decimal, theta: Decimal, m0: Decimal, m_hi: Decimal = D("0.004")) -> tuple[Decimal, Decimal]:
    rem = CF.subtract(CF.subtract(D("0.5"), m0), m_hi)
    assert rem > 0
    Es = [D(0), D(0)] + [E_exact_hi(l, L_lo) for l in range(2, 65)]
    sqrtEs = [D(0), D(0)] + [CC.sqrt(Es[l]) for l in range(2, 65)]

    dp_s = [D(0)] * 65
    for l in range(2, 65):
        best = D(0)
        for nxt in range(0, l // 2 + 1):
            v = CC.add(dp_s[nxt], sqrtEs[l])
            if v > best:
                best = v
        dp_s[l] = best
    S64_hi = max(dp_s)

    c_hi = CC.divide(S64_hi, rem)
    r0_hi = CC.exp(-CF.multiply(L_lo, m0))
    f0_hi = mgf_factor_hi(r0_hi, theta)
    assert f0_hi >= D(1)

    dp_f = [D(0)] * 65
    dp_f[0] = f0_hi
    dp_f[1] = f0_hi
    for l in range(2, 65):
        r_hi = CC.multiply(sqrtEs[l], c_hi)
        f_hi = mgf_factor_hi(r_hi, theta)
        best = D(0)
        for nxt in range(0, l // 2 + 1):
            v = CC.multiply(dp_f[nxt], f_hi)
            if v > best:
                best = v
        dp_f[l] = best

    C_low = max(dp_f)

    M7 = CF.divide(m_hi, D(2))
    e7 = E_high_level_hi(7, L_lo)
    rho7 = CC.divide(e7, M7)
    q4 = CC.divide(D(4), L_lo)
    assert CC.multiply(D(2), CC.power(q4, 32)) <= D("0.5"), f"tail ratio > 0.5 at L={L_lo}"
    assert CC.multiply(theta, rho7) <= D("0.01"), f"theta*rho7 > 0.01 at L={L_lo}"
    tail_factor = CC.exp(CC.multiply(CC.multiply(D(2), theta), rho7))
    return CC.multiply(C_low, tail_factor), S64_hi


def exact_geom_sum_tail_hi(rhos_hi: list[Decimal], I: int) -> Decimal:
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
            new[t] = CF.add(CF.multiply(r, new[t - 1]), CF.multiply(p_lo, dp[t - 1]))
        dp = new
    tot_lo = D(0)
    for v in dp:
        tot_lo = CF.add(tot_lo, v)
    return CC.subtract(D(1), tot_lo)


def make_finite_rhos_from_Es(Es: list[Decimal], L_lo: Decimal, alpha_pow: str = "0.50") -> list[Decimal] | None:
    best_rhos = None
    best_sum = D("999999")
    if alpha_pow == "0.50":
        ws = [CF.sqrt(e) for e in Es]
    else:
        ap = D(alpha_pow)
        ws = [CF.exp(CF.multiply(ap, CF.ln(e))) if e > 0 else D(0) for e in Es]
    sw = sum(ws)
    for m0_str in ["0.08", "0.10", "0.12", "0.14", "0.16", "0.18", "0.20", "0.22", "0.24", "0.28", "0.32"]:
        m0 = D(m0_str)
        rem = D("0.5") - m0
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
            best_rhos = rr
    return best_rhos


def certify_K7() -> dict:
    t0 = time.monotonic()
    K = D("7")
    L_tail = D("5.8")
    theta = D("1.8")
    m0_tail = D("0.14")

    # Case 0 (l = 1): 3.5 / ln(2) > 5
    exp0 = CF.divide(D("3.5"), LN2_HI)
    assert exp0 > D(5)

    C_prod, S64_tail = halving_tree_C_prod_hi(L_tail, theta, m0_tail)
    log2_theta_lo = log2_lo(theta)
    log2_C_hi = log2_hi(C_prod)
    x_coeff_lo = CF.divide(K, L_tail)
    x_need_hi = CC.divide(D(1), log2_theta_lo)
    x_slack = CF.subtract(x_coeff_lo, x_need_hi)
    assert x_slack > 0, f"x_slack={x_slack}"

    S0_num = CC.add(CC.add(D(2), CC.divide(K, L_tail)), CC.divide(log2_C_hi, log2_theta_lo))
    S0_den = CF.subtract(x_coeff_lo, D(1))
    S0_hi = CC.divide(S0_num, S0_den)
    J0 = int(CC.to_integral_value(S0_hi))
    print(f"K=7 TAIL (5.8, 1.8, m0=0.14): C_prod={str(C_prod)[:10]}, log2(C)={str(log2_C_hi)[:8]}, S64={str(S64_tail)[:8]}, x_slack={str(x_slack)[:8]}, J0={J0} (exact {str(S0_hi)[:8]})")

    def mgf_x_tail(log2_l_min_lo: Decimal, num_levels: int) -> Decimal:
        r1 = CC.subtract(CC.add(D(num_levels + 1), CC.divide(log2_C_hi, log2_theta_lo)), CF.multiply(x_coeff_lo, log2_l_min_lo))
        return D(0) if r1 <= 0 else CC.divide(r1, x_slack)

    # Precompute halving-tree MGF constants ONCE (zero math change, huge speedup)
    tree_mgf_table = []
    for L_try_str in ["5.7", "5.8", "6.0", "6.2"]:
        L_try = D(L_try_str)
        for th_str, m0_str in [("1.8", "0.14"), ("1.7", "0.14"), ("1.9", "0.13")]:
            th = D(th_str)
            m0 = D(m0_str)
            try:
                Cp, _ = halving_tree_C_prod_hi(L_try, th, m0)
                tree_mgf_table.append((L_try, th, Cp))
            except AssertionError:
                continue

    def try_tree_mgf_on_box(B_lo: Decimal, eps_lo: Decimal, num_levels: int) -> Decimal:
        best = D("999")
        for L_try, th, Cp in tree_mgf_table:
            I = int(CF.to_integral_value(CF.divide(B_lo, L_try)))
            if I <= num_levels + 1:
                continue
            exp_m = I - num_levels - 1
            pr_hi = CC.divide(Cp, CF.power(th, exp_m))
            rat = CC.divide(pr_hi, eps_lo)
            if rat < best:
                best = rat
        return best

    def cert_exact_l(label: str, exact_l_list: list[int], log2_l_min_lo: Decimal, num_levels: int) -> tuple[bool, Decimal, tuple]:
        x_tail = mgf_x_tail(log2_l_min_lo, num_levels)
        stack = [(D(0), x_tail)]
        local_boxes = 0
        local_max_rat = D(0)
        local_worst = None
        while stack:
            a, b = stack.pop()
            B_lo = CF.multiply(K, CF.add(log2_l_min_lo, a))
            eps_lo = CF.exp(-CC.multiply(b, LN2_HI))
            # Fast exact-path MGF check for large x (closes x >= ~15 in 1 box!)
            passed = False
            best_rat = D("999")
            I_lo = num_levels
            I_hi = max(I_lo, int(CF.to_integral_value(CF.divide(B_lo, D("4.2")))))
            if len(exact_l_list) == 1 and exact_l_list[0] == 2:
                I_hi = max(I_lo, int(CF.to_integral_value(CF.divide(B_lo, D("3.0")))))
                I_mid = max(I_lo, min(I_hi, int(CF.to_integral_value(CF.divide(B_lo, D("3.6"))))))
            else:
                I_mid = max(I_lo, min(I_hi, int(CF.to_integral_value(CF.divide(B_lo, D("5.4"))))))
            # Quick exact-path MGF check at I = int(B_lo / 5.5) when B_lo is big
            if B_lo >= D(120):
                for L_try_str, th_str in [("5.8", "1.8"), ("6.2", "1.9"), ("4.5", "1.5"), ("3.8", "1.35")]:
                    L_try = D(L_try_str)
                    I_try = int(CF.to_integral_value(CF.divide(B_lo, L_try)))
                    if I_try <= num_levels:
                        continue
                    th = D(th_str)
                    Es_try = [E_exact_hi(lc, L_try) for lc in exact_l_list]
                    for ap in ("0.50",):
                        rhos = make_finite_rhos_from_Es(Es_try, L_try, ap)
                        if rhos is None or CC.multiply(th, max(rhos)) >= D("0.98"):
                            continue
                        Cp = D(1)
                        for r in rhos:
                            Cp = CC.multiply(Cp, mgf_factor_hi(r, th))
                        pr_hi = CC.divide(Cp, CF.power(th, I_try - num_levels))
                        rat = CC.divide(pr_hi, eps_lo)
                        if rat < best_rat:
                            best_rat = rat
                        if pr_hi < eps_lo:
                            passed = True
                            break
                    if passed:
                        break
            if not passed:
                cands = sorted(range(I_lo, I_hi + 1), key=lambda z: abs(z - I_mid))
                for I in cands[:18]:
                    L_lo = CF.divide(B_lo, D(I))
                    if L_lo <= D("3.0"):
                        continue
                    Es = [E_exact_hi(lc, L_lo) for lc in exact_l_list]
                    for ap in ("0.50", "0.58", "0.62"):
                        rhos = make_finite_rhos_from_Es(Es, L_lo, ap)
                        if rhos is None:
                            continue
                        pr_hi = exact_geom_sum_tail_hi(rhos, I)
                        rat = CC.divide(pr_hi, eps_lo)
                        if rat < best_rat:
                            best_rat = rat
                        if pr_hi < eps_lo:
                            passed = True
                            break
                    if passed:
                        break
            if passed:
                local_boxes += 1
                if best_rat > local_max_rat:
                    local_max_rat = best_rat
                    local_worst = (label, str(a)[:8], str(b)[:8], str(best_rat)[:10])
            else:
                if b - a < D("0.0005"):
                    print(f"FAIL {label}: [{str(a)[:8]}, {str(b)[:8]}] best_rat={str(best_rat)[:10]}")
                    return False, best_rat, (label, str(a)[:8], str(b)[:8], str(best_rat)[:10])
                mid = (a + b) / D(2)
                stack.append((mid, b))
                stack.append((a, mid))
        return True, local_max_rat, (local_boxes, local_worst)

    def cert_dyadic_J(label: str, J: int, l_min: int, num_levels: int | None = None) -> tuple[bool, Decimal, tuple]:
        log2_l_min_lo = log2_lo(D(l_min))
        if num_levels is None:
            num_levels = J + 1
        x_tail = mgf_x_tail(log2_l_min_lo, num_levels)
        stack = [(D(0), x_tail)]
        local_boxes = 0
        local_max_rat = D(0)
        local_worst = None

        while stack:
            a, b = stack.pop()
            B_lo = CF.multiply(K, CF.add(log2_l_min_lo, a))
            eps_lo = CF.exp(-CC.multiply(b, LN2_HI))
            rat = try_tree_mgf_on_box(B_lo, eps_lo, num_levels)
            if rat < D(1):
                local_boxes += 1
                if rat > local_max_rat:
                    local_max_rat = rat
                    local_worst = (label, str(a)[:8], str(b)[:8], str(rat)[:10])
                continue
            I_lo = num_levels
            I_hi = max(I_lo, int(CF.to_integral_value(CF.divide(B_lo, D("4.3")))))
            I_mid = max(I_lo, min(I_hi, int(CF.to_integral_value(CF.divide(B_lo, D("5.4"))))))
            cands = sorted(range(I_lo, I_hi + 1), key=lambda z: abs(z - I_mid))
            passed = False
            best_rat = rat
            for I in cands[:10]:
                L_lo = CF.divide(B_lo, D(I))
                if L_lo <= D("4.1"):
                    continue
                Es_hi = [E_high_level_tight_hi(j, L_lo) if J <= 11 else E_high_level_hi(j, L_lo) for j in range(7, J + 1)]
                m_hi = D("0.002")
                for mh_cand in (D("0.0005"), D("0.002"), D("0.01"), D("0.025")):
                    rhos_try = [CC.divide(Es_hi[idx], CF.divide(mh_cand, D(2 ** (idx + 1)))) for idx in range(len(Es_hi))]
                    if max(rhos_try) < D("0.5"):
                        m_hi = mh_cand
                        rhos_hi = rhos_try
                        break
                else:
                    continue
                Es_low = [D(0), D(0)] + [E_exact_hi(lc, L_lo) for lc in range(2, 65)]
                sqrtEs = [D(0), D(0)] + [CC.sqrt(Es_low[lc]) for lc in range(2, 65)]
                dp_s = [D(0)] * 65
                for lc in range(2, 65):
                    best_s = D(0)
                    for nxt in range(0, lc // 2 + 1):
                        v = CC.add(dp_s[nxt], sqrtEs[lc])
                        if v > best_s:
                            best_s = v
                    dp_s[lc] = best_s
                S64_hi = max(dp_s)

                for m0_str in ["0.10", "0.12", "0.13", "0.14", "0.15", "0.16", "0.17", "0.18", "0.20"]:
                    m0 = D(m0_str)
                    rem = CF.subtract(CF.subtract(D("0.5"), m0), m_hi)
                    if rem <= 0:
                        continue
                    c_hi = CC.divide(S64_hi, rem)
                    r0_hi = CC.exp(-CF.multiply(L_lo, m0))
                    if r0_hi >= D("0.98"):
                        continue
                    base_pmf = [D(0)] * (I + 1)
                    base_pmf[0] = D(1)
                    skip = False
                    for r in [r0_hi] + rhos_hi:
                        p_lo = CF.subtract(D(1), r)
                        if p_lo <= 0:
                            skip = True
                            break
                        new_pmf = [D(0)] * (I + 1)
                        for t in range(1, I + 1):
                            new_pmf[t] = CF.add(CF.multiply(r, new_pmf[t - 1]), CF.multiply(p_lo, base_pmf[t - 1]))
                        base_pmf = new_pmf
                    if skip:
                        continue
                    cdf0 = [D(0)] * (I + 1)
                    acc = D(0)
                    for t in range(I + 1):
                        acc = CF.add(acc, base_pmf[t])
                        cdf0[t] = acc
                    cdfs = [None] * 65
                    cdfs[0] = cdf0
                    cdfs[1] = cdf0
                    for lc in range(2, 65):
                        r = CC.multiply(sqrtEs[lc], c_hi)
                        p_lo = CF.subtract(D(1), r)
                        if p_lo <= 0:
                            skip = True
                            break
                        min_prev = [D(0)] * (I + 1)
                        for t in range(I + 1):
                            mv = cdfs[0][t]
                            for nxt in range(1, lc // 2 + 1):
                                if cdfs[nxt][t] < mv:
                                    mv = cdfs[nxt][t]
                            min_prev[t] = mv
                        cur = [D(0)] * (I + 1)
                        for t in range(1, I + 1):
                            cur[t] = CF.add(CF.multiply(r, cur[t - 1]), CF.multiply(p_lo, min_prev[t - 1]))
                        cdfs[lc] = cur
                    if skip:
                        continue
                    worst_surv_lo = min(cdfs[s][I] for s in range(65))
                    pr_hi = CC.subtract(D(1), worst_surv_lo)
                    rat_try = CC.divide(pr_hi, eps_lo)
                    if rat_try < best_rat:
                        best_rat = rat_try
                    if pr_hi < eps_lo:
                        passed = True
                        break
                if passed:
                    break
            if passed:
                local_boxes += 1
                if best_rat > local_max_rat:
                    local_max_rat = best_rat
                    local_worst = (label, str(a)[:8], str(b)[:8], str(best_rat)[:10])
            else:
                if b - a < D("0.0005"):
                    print(f"FAIL {label}: [{str(a)[:8]}, {str(b)[:8]}] best_rat={str(best_rat)[:10]}")
                    return False, best_rat, (label, str(a)[:8], str(b)[:8], str(best_rat)[:10])
                mid = (a + b) / D(2)
                stack.append((mid, b))
                stack.append((a, mid))
        return True, local_max_rat, (local_boxes, local_worst)

    total_boxes = 0
    global_max_rat = D(0)
    global_worst = None

    # Case 1: exact l = 2..265
    for l in range(2, 266):
        path = []
        cur = l
        while cur >= 2:
            path.append(cur)
            cur //= 2
        ok, mr, info = cert_exact_l(f"l={l}", path, log2_lo(D(l)), len(path) + 1)
        if not ok:
            return {"ok": False, "failed_at": info, "elapsed_s": round(time.monotonic() - t0, 2)}
        total_boxes += info[0]
        if mr > global_max_rat:
            global_max_rat = mr
            global_worst = info[1]
        if l in (2, 16, 64, 128, 256):
            print(f"  exact l={l}: OK (cum boxes={total_boxes}, max_rat={str(global_max_rat)[:10]})")

    # Case 2: J = 9..J0-1
    # Subcase A: split [257..511] into exact l=257..265 + [266..511] (<= 9 nonzero levels).
    # Subcase B: l = 512 (exact log2(l) = 9 and <= 10 nonzero levels).
    j_cases = [
        ("J=9a", 9, 266, 9),
        ("J=9b", 9, 512, 10),
    ] + [(f"J={J}", J, (1 << (J - 1)) + 1, J + 1) for J in range(10, J0)]
    for label, J, l_min, nlev in j_cases:
        ok, mr, info = cert_dyadic_J(label, J, l_min, nlev)
        if not ok:
            return {"ok": False, "failed_at": info, "elapsed_s": round(time.monotonic() - t0, 2)}
        total_boxes += info[0]
        if mr > global_max_rat:
            global_max_rat = mr
            global_worst = info[1]
        if J in (9, 10, 12, 16, 20, 25, 30, 35, 40, J0 - 1):
            print(f"  {label} (l >= {l_min}, nlev={nlev}): OK ({info[0]} boxes, max_rat={str(mr)[:10]})")

    elapsed = round(time.monotonic() - t0, 2)
    res = {
        "ok": True,
        "K": 7,
        "K_ln_upper": 10.0989,
        "ratio_vs_bell_2023": 6.857,
        "float_free": True,
        "precision_digits": 60,
        "method": "halving_tree_legal_path_dp_plus_exact_geom_sum_cdf",
        "L_tail": str(L_tail),
        "theta_tail": str(theta),
        "m0_tail": str(m0_tail),
        "C_prod_hi": str(C_prod)[:12],
        "S64_tail_hi": str(S64_tail)[:12],
        "log2_C_prod_hi": str(log2_C_hi)[:10],
        "x_slack_lo": str(x_slack)[:10],
        "J0": J0,
        "S0_exact_hi": str(S0_hi)[:10],
        "exact_l_range": [2, 265],
        "dyadic_J_range": [9, J0 - 1],
        "total_boxes": total_boxes,
        "max_pr_over_eps": str(global_max_rat)[:10],
        "worst_box": global_worst,
        "elapsed_s": elapsed,
    }
    with open("/Users/stacc/.gemini/antigravity/scratch/helium_park_pham/cert_pp_k7_tree.json", "w") as f:
        json.dump(res, f, indent=2)
    print("\nCERTIFIED K=7:", json.dumps(res, indent=2))
    return res


if __name__ == "__main__":
    certify_K7()
