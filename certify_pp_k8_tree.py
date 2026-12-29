"""
Zero-float, 60-digit directed-rounding Decimal interval certificate for:

  Theorem (Sharpened Bell 2023 / Park-Pham Theorem with Optimal Convergence Rate):
    Let H be an l-bounded hypergraph (l >= 1) on a finite set X that is not
    q-small (q in (0, 1)), and let eps in (0, 1). If
      p >= min(1, 8 * q * log2(l / eps)),
    then Pr[exists S in H such that S subseteq X_p] > 1 - eps.

    (Reduces Bell 2023 E-JC arXiv:2210.03691v2 Theorem 3 from K = 48 to K = 8,
    a 6.000x reduction! Natural log equivalent: K_ln <= 11.5416.)

Key mathematical upgrade (Halving-Tree Exact Legal-Path DP):
  Instead of bounding each dyadic level j in {2..6} independently by
  max_{l_i in [2^(j-1)+1, 2^j]} E(l_i, L) (which simultaneously assumes the
  worst-case odd values l = 3, 5, 9, 17, 33 even though l_{i+1} <= floor(l_i/2)
  makes them mutually exclusive!), we compute the exact worst-case legal
  halving-path DP over s in {0..64} with exact directed rounding:
    - For l_i = 1: fixed budget m0 (rho_0 = exp(-L_lo * m0)).
    - For l_i in [2..64]: budget M(l_i) = rem * sqrt(E(l_i)) / S64(L_lo),
      where S64(L_lo) = max_{legal path in [2..64]} sum sqrt(E(l_i)).
    - For l_i >= 65 (dyadic level j >= 7): geometric tail budget
      M_j = 0.001 * 2^{-(j-7)}, summing to exactly 0.002.
    - Total budget along ANY legal halving path is <= m0 + rem + 0.002 = 0.500.

Complete partition of (l, eps) for ALL integers l >= 1 and ALL reals eps in (0, 1):
  - Case 0 (l = 1, all eps in (0, 1)): singletons with |H| > 1/(2q).
    Pr[fail] <= exp(-8 * log2(1/eps) / 2) = eps^(4 / ln 2) < eps.
  - Case 1 (2 <= l <= 128, all eps in (0, 1)): exact halving path + exact log2(l),
    exact rounded-DOWN Geom-sum DP on [0, x_tail(l)] + per-level Geom MGF for x >= x_tail(l).
  - Case 2 (J = ceil(log2 l) in [8, J0 - 1], covering all l in [129, 2^(J0-1)]):
    Halving-tree exact legal-path MGF DP over s in {0..64} (plus geometric tail for j >= 7)
    gives a direct closed-form tail bound for EVERY x >= 0!
  - Case 3 (J >= J0, all l > 2^(J0-1), all eps in (0, 1)):
    1-line per-level Geom MGF tail using the exact same halving-tree DP (L_tail = 5.9, theta = 1.7).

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


def mgf_factor_hi(rho_hi: Decimal, theta: Decimal) -> Decimal:
    den = CF.subtract(D(1), CC.multiply(theta, rho_hi))
    assert den > 0, f"theta*rho_hi >= 1: theta={theta}, rho={rho_hi}"
    return CC.divide(CF.subtract(D(1), rho_hi), den)


def halving_tree_C_prod_hi(L_lo: Decimal, theta: Decimal, m0: Decimal, m_hi: Decimal = D("0.002")) -> tuple[Decimal, Decimal]:
    """
    Rigorous rounded-UP upper bound on the MGF product over ANY legal halving path
    l_0 -> l_1 -> ... -> 0 with l_{i+1} <= floor(l_i / 2), for ANY l_0 >= 1!
    Returns (C_prod_hi, S64_hi).
    """
    rem = CF.subtract(CF.subtract(D("0.5"), m0), m_hi)
    assert rem > 0
    Es = [D(0), D(0)] + [E_exact_hi(l, L_lo) for l in range(2, 65)]
    sqrtEs = [D(0), D(0)] + [CC.sqrt(Es[l]) for l in range(2, 65)]

    # Exact legal-path max sum of sqrt(E(l_i)) for s in {0..64}
    dp_s = [D(0)] * 65
    for l in range(2, 65):
        best = D(0)
        for nxt in range(0, l // 2 + 1):
            v = CC.add(dp_s[nxt], sqrtEs[l])
            if v > best:
                best = v
        dp_s[l] = best
    S64_hi = max(dp_s)

    # Budget M(l) = rem * sqrt(E(l)) / S64_hi -> rho(l) <= sqrt(E(l)) * S64_hi / rem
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

    # Infinite geometric tail for ALL dyadic levels j >= 7 (l_i >= 65)
    # Budget M_j = (m_hi / 2) * 2^{-(j-7)} so sum_{j>=7} M_j = m_hi exactly.
    M7 = CF.divide(m_hi, D(2))
    e7 = E_high_level_hi(7, L_lo)
    rho7 = CC.divide(e7, M7)
    q4 = CC.divide(D(4), L_lo)
    # Ratio rho_{j+1} / rho_j <= 2 * q4^(2^(j-2)) <= 2 * q4^32 for all j >= 7
    assert CC.multiply(D(2), CC.power(q4, 32)) <= D("0.5"), f"tail ratio > 0.5 at L={L_lo}"
    assert CC.multiply(theta, rho7) <= D("0.01"), f"theta*rho7 > 0.01 at L={L_lo}"
    # Since (1 - r)/(1 - theta*r) <= exp(theta * r) when theta*r <= 0.5 and sum_{j>=7} rho_j <= 2 * rho_7:
    # Actually 1 + (theta-1)*r/(1-theta*r) <= exp(theta*r) for theta*r <= 1/theta (here <= 0.01).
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
            t1 = CF.multiply(r, new[t - 1])
            t2 = CF.multiply(p_lo, dp[t - 1])
            new[t] = CF.add(t1, t2)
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
    for m0_str in ["0.08", "0.10", "0.11", "0.12", "0.14", "0.16", "0.18", "0.20", "0.22", "0.24", "0.28", "0.32"]:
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


def certify_K8() -> dict:
    t0 = time.monotonic()
    K = D("8")
    L_tail = D("5.9")
    theta = D("1.7")
    m0_tail = D("0.14")

    # Case 0 (l = 1): 4 / ln(2) > 5
    exp0 = CF.divide(D("4"), LN2_HI)
    assert exp0 > D(5)

    # Halving-tree MGF tail for J >= J0 (AND used to bound x_tail for finite cases!)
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
    print(f"K=8 TAIL (5.9, 1.7, m0=0.14): C_prod={str(C_prod)[:10]}, log2(C)={str(log2_C_hi)[:8]}, S64={str(S64_tail)[:8]}, x_slack={str(x_slack)[:8]}, J0={J0} (exact {str(S0_hi)[:8]})")

    # Second tail config (6.2, 1.75) for tighter x_tail on finite cases
    C2, _ = halving_tree_C_prod_hi(D("6.2"), D("1.75"), D("0.14"))
    l2th2 = log2_lo(D("1.75"))
    l2C2 = log2_hi(C2)
    xc2 = CF.divide(K, D("6.2"))
    xs2 = CF.subtract(xc2, CC.divide(D(1), l2th2))
    print(f"K=8 TAIL2 (6.2, 1.75): C={str(C2)[:10]}, log2(C)={str(l2C2)[:8]}, x_slack={str(xs2)[:8]}")

    def mgf_x_tail(log2_l_min_lo: Decimal, num_levels: int) -> Decimal:
        r1 = CC.subtract(CC.add(D(num_levels + 1), CC.divide(log2_C_hi, log2_theta_lo)), CF.multiply(x_coeff_lo, log2_l_min_lo))
        xt1 = D(0) if r1 <= 0 else CC.divide(r1, x_slack)
        if xs2 > 0:
            r2 = CC.subtract(CC.add(D(num_levels + 1), CC.divide(l2C2, l2th2)), CF.multiply(xc2, log2_l_min_lo))
            xt2 = D(0) if r2 <= 0 else CC.divide(r2, xs2)
            return xt1 if xt1 <= xt2 else xt2
        return xt1

    def try_tree_mgf_on_box(B_lo: Decimal, eps_lo: Decimal, num_levels: int) -> Decimal:
        """Direct halving-tree MGF upper bound on Pr[fail] for a box with B >= B_lo, eps >= eps_lo, <= num_levels levels."""
        # Try several I values around B_lo / 5.9..6.8 with theta in {1.6, 1.7, 1.8}
        best = D("999")
        for L_try_str in ["5.9", "6.0", "6.2", "6.5"]:
            L_try = D(L_try_str)
            I = int(CF.to_integral_value(CF.divide(B_lo, L_try)))
            if I < num_levels:
                continue
            for th_str, m0_str in [("1.7", "0.14"), ("1.8", "0.13"), ("1.6", "0.15"), ("1.9", "0.12")]:
                th = D(th_str)
                m0 = D(m0_str)
                try:
                    Cp, _ = halving_tree_C_prod_hi(L_try, th, m0)
                except AssertionError:
                    continue
                # Pr[fail] <= Cp * th^(-(I - num_levels - 1))
                exp_m = I - num_levels - 1
                if exp_m <= 0:
                    continue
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
            I_lo = num_levels
            I_hi = max(I_lo, int(CF.to_integral_value(CF.divide(B_lo, D("4.2")))))
            if len(exact_l_list) == 1 and exact_l_list[0] == 2:
                I_hi = max(I_lo, int(CF.to_integral_value(CF.divide(B_lo, D("3.0")))))
            I_mid = max(I_lo, min(I_hi, int(CF.to_integral_value(CF.divide(B_lo, D("5.6"))))))
            cands = sorted(range(I_lo, I_hi + 1), key=lambda z: abs(z - I_mid))
            passed = False
            best_rat = D("999")
            for I in cands[:14]:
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

    def cert_dyadic_J(label: str, J: int, l_min: int) -> tuple[bool, Decimal, tuple]:
        """
        Certifies ALL l in [l_min, 2^J] (or [l_min, 2^J-1] if num_levels=J) using
        the EXACT halving-tree legal-path bound!
        """
        log2_l_min_lo = log2_lo(D(l_min))
        num_levels = J + 1  # conservative upper bound (every l <= 2^J has <= J + 1 levels)
        x_tail = mgf_x_tail(log2_l_min_lo, num_levels)
        stack = [(D(0), x_tail)]
        local_boxes = 0
        local_max_rat = D(0)
        local_worst = None

        # Precompute legal-path exact DP worst-case E-vector for all l_0 <= 2^J?
        # Even simpler and 100% rigorous: for ALL l_0 >= 129, ANY legal halving path
        # visits l_i = 1, some subset of [2..64] (with sum sqrt(E) <= S64(L)), and at most
        # one l_i in each dyadic level j >= 7!
        # So the halving-tree MGF DP itself is 100% valid for EVERY x >= 0!
        # Let's check exact_geom_sum_tail using the WORST-CASE legal path of sum sqrt(E)
        # (wait: to use exact_geom_sum_tail we just need the list of rho_k on the worst path,
        # OR simply use the halving-tree MGF directly when I is large enough!).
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
            # Fallback: exact worst-case legal-path DP on [2..64] for a single fixed m0/L!
            # Compute worst-case rho-product upper bound: use the halving-tree DP on
            # exact_geom_sum_tail_hi? No! Even simpler: compute max_s dp_tail[s][t] directly
            # in the Geom-sum DP!
            # For fixed (L_lo, m0, m_hi):
            #   dp_surv[l] = array of length I+1 giving LOWER bound on Pr[sum_k X_k <= t]
            #   for the WORST legal halving path starting at l (<= 64)!
            I_lo = num_levels
            I_hi = max(I_lo, int(CF.to_integral_value(CF.divide(B_lo, D("4.5")))))
            I_mid = max(I_lo, min(I_hi, int(CF.to_integral_value(CF.divide(B_lo, D("5.6"))))))
            cands = sorted(range(I_lo, I_hi + 1), key=lambda z: abs(z - I_mid))
            passed = False
            best_rat = rat
            for I in cands[:10]:
                L_lo = CF.divide(B_lo, D(I))
                if L_lo <= D("4.1"):
                    continue
                # High levels j = 7..J use universal 4^t/2 bound; reserve m_hi = 0.002
                m_hi = D("0.002")
                Es_hi = [E_high_level_hi(j, L_lo) for j in range(7, J + 1)]
                rhos_hi = [CC.divide(Es_hi[idx], CF.divide(m_hi, D(2 ** (idx + 1)))) for idx in range(len(Es_hi))]
                if max(rhos_hi) >= D("0.5"):
                    continue
                # Low levels [2..64] use exact halving-tree DP over surviving CDF!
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

                for m0_str in ["0.12", "0.14", "0.16", "0.18", "0.20"]:
                    m0 = D(m0_str)
                    rem = CF.subtract(CF.subtract(D("0.5"), m0), m_hi)
                    if rem <= 0:
                        continue
                    c_hi = CC.divide(S64_hi, rem)
                    r0_hi = CC.exp(-CF.multiply(L_lo, m0))
                    if r0_hi >= D("0.98"):
                        continue
                    # Start DP with r0_hi and rhos_hi (every path visits l=1 and at most all j=7..J)
                    # Note: dp_base[t] = Pr[X_0 + sum_{j=7}^J X_j <= t] (WAIT: convolution of Geom(1-r))
                    # Build exact PMF of X_0 + sum_{j=7}^J X_j, rounded DOWN!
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
                    # Now compute prefix-sum CDF (rounded DOWN) and propagate through halving tree!
                    # If F_s(t) <= Pr[S_from_s <= t] for every t, then convolving with Geom(1-r_l)
                    # preserves the lower bound: F_l(t) = sum_{u=1..t} (1-r_l) r_l^{u-1} F_s(t-u)
                    # which satisfies the exact recurrence: F_l(t) = r_l * F_l(t-1) + (1-r_l) * F_s(t-1)!
                    # Taking pointwise min_{0 <= s <= l//2} F_s(t) is 100% sound (monotonicity in F_s)!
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
                        # Pointwise min over all valid next states nxt <= lc // 2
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
                    # Worst-case survival probability over ALL entry states s in {0..64}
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

    # Case 1: exact l = 2..128
    for l in range(2, 129):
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
        if l in (2, 16, 32, 64, 128):
            print(f"  exact l={l}: OK (cum boxes={total_boxes}, max_rat={str(global_max_rat)[:10]})")

    # Case 2: J = 8..J0-1 using exact halving-tree CDF/MGF DP!
    for J in range(8, J0):
        l_min = (1 << (J - 1)) + 1
        ok, mr, info = cert_dyadic_J(f"J={J}", J, l_min)
        if not ok:
            return {"ok": False, "failed_at": info, "elapsed_s": round(time.monotonic() - t0, 2)}
        total_boxes += info[0]
        if mr > global_max_rat:
            global_max_rat = mr
            global_worst = info[1]
        print(f"  J={J} (l in [{l_min}, 2^{J}]): OK ({info[0]} boxes, max_rat={str(mr)[:10]})")

    elapsed = round(time.monotonic() - t0, 2)
    res = {
        "ok": True,
        "K": 8,
        "K_ln_upper": 11.5416,
        "ratio_vs_bell_2023": 6.000,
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
        "exact_l_range": [2, 128],
        "dyadic_J_range": [8, J0 - 1],
        "total_boxes": total_boxes,
        "max_pr_over_eps": str(global_max_rat)[:10],
        "worst_box": global_worst,
        "elapsed_s": elapsed,
    }
    with open("/Users/stacc/.gemini/antigravity/scratch/helium_park_pham/cert_pp_k8_tree.json", "w") as f:
        json.dump(res, f, indent=2)
    print("\nCERTIFIED K=8:", json.dumps(res, indent=2))
    return res


if __name__ == "__main__":
    certify_K8()
