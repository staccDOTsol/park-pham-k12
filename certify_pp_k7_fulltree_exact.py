"""
Zero-float, 60-digit directed-rounding Decimal interval certificate for:

  Theorem (Sharpened Bell 2023 / Park-Pham Theorem with Optimal Convergence Rate):
    Let H be an l-bounded hypergraph (l >= 1) on a finite set X that is not
    q-small (q in (0, 1)), and let eps in (0, 1). If
      p >= min(1, 7 * q * log2(l / eps)),
    then Pr[exists S in H such that S subseteq X_p] > 1 - eps.

    (Reduces Bell 2023 E-JC arXiv:2210.03691v2 Theorem 3 from K = 48 to K = 7,
    a 6.857x reduction! Natural log equivalent: K_ln <= 10.0989.)

FULL HALVING-TREE DP (exact depth, zero greedy-path assumptions anywhere):
  - Every integer l >= 1 has exact halving depth <= J = l.bit_length(),
    since l -> nxt <= floor(l / 2) strictly decreases bit_length() by >= 1.
  - Case 0 (l = 1, all eps in (0, 1)): singletons with |H| > 1/(2q).
    Pr[fail] <= exp(-7 * log2(1/eps) / 2) = eps^(3.5 / ln 2) < eps.
  - Case 1 (2 <= l <= 79, all eps in (0, 1)): FULL Halving-Tree DP over ALL
    legal transitions l_{i+1} <= floor(l_i / 2) inside {0..79}.
  - Case 2 (J = l.bit_length() in [7, J0 - 1], covering [80, 127] and all
    [2^(J-1), 2^J - 1] for J = 8..J0-1):
    EXACT-depth partition with K_DP = 63 (max depth 6 on {0..63}) plus one
    high-level geometric bound per dyadic block [2^(j-1), 2^j - 1] for j = 7..J
    (exact max over [80, 127] for J=7, exact max for j = 7, 8, 9; universal
    0.5 * 4^t geometric tail for j >= 10).
    Total geometric steps <= 6 + (J - 6) = J = l.bit_length() exactly!
  - Case 3 (J >= J0, all l >= 2^(J0-1), all eps in (0, 1)):
    1-line halving-tree MGF tail using K_DP = 63 + tail factor for all j >= 7.

Zero external dependencies AND zero IEEE-754 floating-point literals anywhere.
"""

from decimal import Decimal, getcontext, ROUND_FLOOR, ROUND_CEILING
import json
from pathlib import Path
import time

getcontext().prec = 60
D = Decimal

CF = getcontext().copy()
CF.rounding = ROUND_FLOOR
CC = getcontext().copy()
CC.rounding = ROUND_CEILING

LN2_LO = CF.ln(D(2))
LN2_HI = CC.ln(D(2))
BUDGET = D("0.5")
K_DP = 63


def log2_hi(x: Decimal) -> Decimal:
    return CC.divide(CC.ln(x), LN2_LO) if x >= 1 else CC.divide(CC.ln(x), LN2_HI)


def log2_lo(x: Decimal) -> Decimal:
    return CF.divide(CF.ln(x), LN2_HI) if x >= 1 else CF.divide(CF.ln(x), LN2_LO)


def E_exact_hi(l_cur: int, L_lo: Decimal) -> Decimal:
    """Upper bound on sum_{t = floor(l/2) + 1}^{l} C(l, t) * L_lo^{-t}."""
    s = D(0)
    comb = 1
    t_lo = l_cur // 2 + 1
    for t in range(1, l_cur + 1):
        comb = comb * (l_cur - t + 1) // t
        if t >= t_lo:
            s = CC.add(s, CC.divide(D(comb), CF.power(L_lo, t)))
    return s


def E_high_level_hi(j: int, L_lo: Decimal) -> Decimal:
    """Universal upper bound on E_exact_hi(l, L_lo) for ALL l in [2^(j-1), 2^j - 1], j >= 7."""
    assert j >= 7 and L_lo > D(4)
    q_hi = CC.divide(D(4), L_lo)
    exp_t = (1 << (j - 2)) + 1
    num = CC.multiply(D("0.5"), CC.power(q_hi, exp_t))
    den = CF.subtract(D(1), q_hi)
    return CC.divide(num, den)


def E_high_level_tight_hi(j: int, L_lo: Decimal) -> Decimal:
    """Exact max over [2^(j-1), 2^j - 1] for j = 7, 8, 9; universal geometric tail for j >= 10."""
    if j == 7:
        return max(E_exact_hi(l, L_lo) for l in range(64, 128))
    if j == 8:
        return max(E_exact_hi(l, L_lo) for l in range(128, 256))
    if j == 9:
        return max(E_exact_hi(l, L_lo) for l in range(256, 512))
    return E_high_level_hi(j, L_lo)


def mgf_factor_hi(rho_hi: Decimal, theta: Decimal) -> Decimal:
    den = CF.subtract(D(1), CC.multiply(theta, rho_hi))
    assert den > 0, f"theta*rho_hi >= 1: theta={theta}, rho={rho_hi}"
    return CC.divide(CF.subtract(D(1), rho_hi), den)


def halving_tree_C_prod_hi(L_lo: Decimal, theta: Decimal, m0: Decimal, m_hi: Decimal = D("0.004")) -> tuple[Decimal, Decimal]:
    """Upper bound on MGF constant C_prod across ALL legal paths using K_DP = 63 + tail j >= 7."""
    rem = CF.subtract(CF.subtract(BUDGET, m0), m_hi)
    assert rem > 0
    Es = [D(0), D(0)] + [E_exact_hi(l, L_lo) for l in range(2, K_DP + 1)]
    ws_hi = [D(0), D(0)] + [CC.sqrt(Es[l]) for l in range(2, K_DP + 1)]
    ws_lo = [D(0), D(0)] + [CF.sqrt(Es[l]) for l in range(2, K_DP + 1)]

    dp_s = [D(0)] * (K_DP + 1)
    for l in range(2, K_DP + 1):
        dp_s[l] = max(CC.add(dp_s[nxt], ws_hi[l]) for nxt in range(0, l // 2 + 1))
    S_hi = max(dp_s)

    r0_hi = CC.exp(-CF.multiply(L_lo, m0))
    f0_hi = mgf_factor_hi(r0_hi, theta)
    assert f0_hi >= D(1)

    dp_f = [D(0)] * (K_DP + 1)
    dp_f[0] = f0_hi
    dp_f[1] = f0_hi
    for l in range(2, K_DP + 1):
        M_lo = CF.divide(CF.multiply(rem, ws_lo[l]), S_hi)
        r_hi = CC.divide(Es[l], M_lo)
        f_hi = mgf_factor_hi(r_hi, theta)
        dp_f[l] = max(CC.multiply(dp_f[nxt], f_hi) for nxt in range(0, l // 2 + 1))

    C_low = max(dp_f)

    M7 = CF.divide(m_hi, D(2))
    e7 = E_high_level_hi(7, L_lo)
    rho7 = CC.divide(e7, M7)
    q4 = CC.divide(D(4), L_lo)
    assert CC.multiply(D(2), CC.power(q4, 32)) <= D("0.5"), f"tail ratio > 0.5 at L={L_lo}"
    assert CC.multiply(theta, rho7) <= D("0.01"), f"theta*rho7 > 0.01 at L={L_lo}"
    tail_factor = CC.exp(CC.multiply(CC.multiply(D(2), theta), rho7))
    return CC.multiply(C_low, tail_factor), S_hi


def certify_K7_fulltree_exact() -> dict:
    t0 = time.monotonic()
    K = D("7")
    L_tail = D("5.8")
    theta = D("1.8")
    m0_tail = D("0.14")

    # Case 0 (l = 1): 3.5 / ln(2) > 5 > 1
    exp0 = CF.divide(D("3.5"), LN2_HI)
    assert exp0 > D(5)

    C_prod, S63_tail = halving_tree_C_prod_hi(L_tail, theta, m0_tail)
    log2_theta_lo = log2_lo(theta)
    log2_C_hi = log2_hi(C_prod)
    x_coeff_lo = CF.divide(K, L_tail)
    x_need_hi = CC.divide(D(1), log2_theta_lo)
    x_slack = CF.subtract(x_coeff_lo, x_need_hi)
    assert x_slack > 0, f"x_slack={x_slack}"

    # Case 3 threshold J0: for all J >= J0, l >= 2^(J-1), log2(l) >= J - 1.
    # Need I >= J + 1 + log2(C_prod) / log2(theta), where I = floor(B/L) > B/L - 1.
    # Sufficient: (K / L) * (J - 1) - 1 >= J + log2(C_prod) / log2(theta)
    #   <=> (K / L - 1) * J >= 1 + K / L + log2(C_prod) / log2(theta).
    S0_num = CC.add(CC.add(D(1), CC.divide(K, L_tail)), CC.divide(log2_C_hi, log2_theta_lo))
    S0_den = CF.subtract(x_coeff_lo, D(1))
    S0_hi = CC.divide(S0_num, S0_den)
    J0 = int(CC.to_integral_value(S0_hi))
    print(f"K=7 EXACT-DEPTH FULL-TREE TAIL (5.8, 1.8, m0=0.14, K_DP=63): C_prod={str(C_prod)[:10]}, log2(C)={str(log2_C_hi)[:8]}, S63={str(S63_tail)[:8]}, x_slack={str(x_slack)[:8]}, J0={J0} (exact {str(S0_hi)[:8]})")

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

    def mgf_x_tail(log2_l_min_lo: Decimal, num_levels: int) -> Decimal:
        r1 = CC.subtract(CC.add(D(num_levels), CC.divide(log2_C_hi, log2_theta_lo)), CF.multiply(x_coeff_lo, log2_l_min_lo))
        return D(0) if r1 <= 0 else CC.divide(r1, x_slack)

    def try_tree_mgf_on_box(B_lo: Decimal, eps_lo: Decimal, num_levels: int) -> Decimal:
        best = D("999")
        for L_try, th, Cp in tree_mgf_table:
            I = int(CF.to_integral_value(CF.divide(B_lo, L_try)))
            if I <= num_levels:
                continue
            exp_m = I - num_levels
            pr_hi = CC.divide(Cp, CF.power(th, exp_m))
            rat = CC.divide(pr_hi, eps_lo)
            if rat < best:
                best = rat
        return best

    def cert_exact_k_tree(label: str, k_val: int, log2_l_min_lo: Decimal, num_levels: int) -> tuple[bool, Decimal, tuple]:
        """FULL Halving-Tree DP for exact 2 <= k_val <= 63 over ALL legal paths l_{i+1} <= floor(l_i/2)."""
        x_tail = mgf_x_tail(log2_l_min_lo, num_levels)
        stack = [(D(0), x_tail)]
        local_boxes = 0
        local_max_rat = D(0)
        local_worst = None
        while stack:
            a, b = stack.pop()
            B_lo = CF.multiply(K, CF.add(log2_l_min_lo, a))
            eps_lo = CF.exp(-CC.multiply(b, LN2_HI))
            passed = False
            best_rat = D("999")
            if B_lo >= D(90):
                rat_t = try_tree_mgf_on_box(B_lo, eps_lo, num_levels)
                if rat_t < best_rat:
                    best_rat = rat_t
                if rat_t < D(1):
                    passed = True
                if not passed:
                    for L_try_str, th_str in [("5.8", "1.8"), ("6.2", "1.9"), ("4.5", "1.5"), ("3.8", "1.35")]:
                        L_try = D(L_try_str)
                        I_try = int(CF.to_integral_value(CF.divide(B_lo, L_try)))
                        if I_try <= num_levels:
                            continue
                        th = D(th_str)
                        Es_all = [D(0), D(0)] + [E_exact_hi(lc, L_try) for lc in range(2, k_val + 1)]
                        ws_hi = [D(0), D(0)] + [CC.sqrt(Es_all[lc]) for lc in range(2, k_val + 1)]
                        ws_lo = [D(0), D(0)] + [CF.sqrt(Es_all[lc]) for lc in range(2, k_val + 1)]
                        dp_s = [D(0)] * (k_val + 1)
                        for lc in range(2, k_val + 1):
                            dp_s[lc] = max(CC.add(dp_s[nxt], ws_hi[lc]) for nxt in range(0, lc // 2 + 1))
                        Sk_hi = max(dp_s)
                        for m0_str in ["0.10", "0.14", "0.18", "0.22"]:
                            m0 = D(m0_str)
                            rem = CF.subtract(BUDGET, m0)
                            r0_hi = CC.exp(-CF.multiply(L_try, m0))
                            if CC.multiply(th, r0_hi) >= D("0.98"):
                                continue
                            f0_hi = mgf_factor_hi(r0_hi, th)
                            dp_f = [D(0)] * (k_val + 1)
                            dp_f[0] = f0_hi
                            dp_f[1] = f0_hi
                            skip = False
                            for lc in range(2, k_val + 1):
                                M_lo = CF.divide(CF.multiply(rem, ws_lo[lc]), Sk_hi)
                                r_hi = CC.divide(Es_all[lc], M_lo)
                                if CC.multiply(th, r_hi) >= D("0.98"):
                                    skip = True
                                    break
                                f_hi = mgf_factor_hi(r_hi, th)
                                dp_f[lc] = max(CC.multiply(dp_f[nxt], f_hi) for nxt in range(0, lc // 2 + 1))
                            if skip:
                                continue
                            pr_hi = CC.divide(dp_f[k_val], CF.power(th, I_try - num_levels))
                            rat = CC.divide(pr_hi, eps_lo)
                            if rat < best_rat:
                                best_rat = rat
                            if pr_hi < eps_lo:
                                passed = True
                                break
                        if passed:
                            break

            if not passed:
                I_lo = num_levels
                if k_val == 2:
                    I_hi = max(I_lo, int(CF.to_integral_value(CF.divide(B_lo, D("3.0")))))
                    I_mid = max(I_lo, min(I_hi, int(CF.to_integral_value(CF.divide(B_lo, D("3.6"))))))
                else:
                    I_hi = max(I_lo, int(CF.to_integral_value(CF.divide(B_lo, D("4.2")))))
                    I_mid = max(I_lo, min(I_hi, int(CF.to_integral_value(CF.divide(B_lo, D("5.4"))))))
                cands = sorted(range(I_lo, I_hi + 1), key=lambda z: abs(z - I_mid))
                for I in cands[:16]:
                    L_lo = CF.divide(B_lo, D(I))
                    if L_lo <= D("3.0"):
                        continue
                    Es_all = [D(0), D(0)] + [E_exact_hi(lc, L_lo) for lc in range(2, k_val + 1)]
                    for ap in ("0.50", "0.58"):
                        if ap == "0.50":
                            ws_hi = [D(0), D(0)] + [CC.sqrt(Es_all[lc]) for lc in range(2, k_val + 1)]
                            ws_lo = [D(0), D(0)] + [CF.sqrt(Es_all[lc]) for lc in range(2, k_val + 1)]
                        else:
                            ap_d = D(ap)
                            ws_hi = [D(0), D(0)] + [CC.exp(CC.multiply(ap_d, CC.ln(Es_all[lc]))) for lc in range(2, k_val + 1)]
                            ws_lo = [D(0), D(0)] + [CF.exp(CC.multiply(ap_d, CF.ln(Es_all[lc]))) for lc in range(2, k_val + 1)]
                        dp_s = [D(0)] * (k_val + 1)
                        for lc in range(2, k_val + 1):
                            dp_s[lc] = max(CC.add(dp_s[nxt], ws_hi[lc]) for nxt in range(0, lc // 2 + 1))
                        Sk_hi = max(dp_s)
                        for m0_str in ["0.08", "0.10", "0.12", "0.14", "0.16", "0.18", "0.20", "0.24", "0.28"]:
                            m0 = D(m0_str)
                            rem = CF.subtract(BUDGET, m0)
                            r0_hi = CC.exp(-CF.multiply(L_lo, m0))
                            if r0_hi >= D("0.98"):
                                continue
                            p0_lo = CF.subtract(D(1), r0_hi)
                            cdf0 = [D(0)] * (I + 1)
                            for t in range(1, I + 1):
                                cdf0[t] = CF.add(CF.multiply(r0_hi, cdf0[t - 1]), p0_lo)
                            cdfs = [None] * (k_val + 1)
                            cdfs[0] = cdf0
                            cdfs[1] = cdf0
                            skip = False
                            for lc in range(2, k_val + 1):
                                M_lo = CF.divide(CF.multiply(rem, ws_lo[lc]), Sk_hi)
                                r = CC.divide(Es_all[lc], M_lo)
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
                            pr_hi = CC.subtract(D(1), cdfs[k_val][I])
                            rat = CC.divide(pr_hi, eps_lo)
                            if rat < best_rat:
                                best_rat = rat
                            if pr_hi < eps_lo:
                                passed = True
                                break
                        if passed:
                            break
                    if passed:
                        break
            if passed:
                local_boxes += 1
                if best_rat > local_max_rat:
                    local_max_rat = best_rat
                    local_worst = (label, str(a)[:8], str(b)[:8], str(best_rat)[:10])
            else:
                if b - a < D("0.0001"):
                    print(f"FAIL {label}: [{str(a)[:8]}, {str(b)[:8]}] best_rat={str(best_rat)[:10]}")
                    return False, best_rat, (label, str(a)[:8], str(b)[:8], str(best_rat)[:10])
                mid = (a + b) / D(2)
                stack.append((mid, b))
                stack.append((a, mid))
        return True, local_max_rat, (local_boxes, local_worst)

    def cert_dyadic_J(label: str, J: int, l_min_override: int | None = None) -> tuple[bool, Decimal, tuple]:
        """Exact-depth Halving-Tree DP for ALL l in [l_min, 2^J - 1] (num_levels = J, K_DP = 63)."""
        l_min = (1 << (J - 1)) if l_min_override is None else l_min_override
        num_levels = J
        log2_l_min_lo = D(J - 1) if l_min_override is None else log2_lo(D(l_min))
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
            I_mid = max(I_lo, min(I_hi, int(CF.to_integral_value(CF.divide(B_lo, D("5.6"))))))
            cands = sorted(range(I_lo, I_hi + 1), key=lambda z: abs(z - I_mid))
            passed = False
            best_rat = rat
            for I in cands[:12]:
                L_lo = CF.divide(B_lo, D(I))
                if L_lo <= D("4.1"):
                    continue
                Es_hi = [
                    (max(E_exact_hi(lc, L_lo) for lc in range(l_min, 128)) if (j == 7 and J == 7 and l_min > 64) else
                     (E_high_level_tight_hi(j, L_lo) if J <= 10 else E_high_level_hi(j, L_lo)))
                    for j in range(7, J + 1)
                ]
                Es_low = [D(0), D(0)] + [E_exact_hi(lc, L_lo) for lc in range(2, K_DP + 1)]
                mh_grid = (D("0.00005"), D("0.0001"), D("0.0002"), D("0.0005"), D("0.002"), D("0.01")) if J <= 9 else (D("0.0005"), D("0.002"), D("0.01"), D("0.025"))
                n_hi = len(Es_hi)
                for m_hi in mh_grid:
                    if n_hi == 1:
                        rhos_hi = [CC.divide(Es_hi[0], m_hi)]
                    else:
                        rhos_hi = [
                            CC.divide(
                                Es_hi[idx],
                                CF.divide(m_hi, D(2 ** (idx + 1 if idx < n_hi - 1 else idx))),
                            )
                            for idx in range(n_hi)
                        ]
                    if max(rhos_hi) >= D("0.5"):
                        continue
                    for ap in ("0.50", "0.58"):
                        if ap == "0.50":
                            ws_hi = [D(0), D(0)] + [CC.sqrt(Es_low[lc]) for lc in range(2, K_DP + 1)]
                            ws_lo = [D(0), D(0)] + [CF.sqrt(Es_low[lc]) for lc in range(2, K_DP + 1)]
                        else:
                            ap_d = D(ap)
                            ws_hi = [D(0), D(0)] + [CC.exp(CC.multiply(ap_d, CC.ln(Es_low[lc]))) for lc in range(2, K_DP + 1)]
                            ws_lo = [D(0), D(0)] + [CF.exp(CC.multiply(ap_d, CF.ln(Es_low[lc]))) for lc in range(2, K_DP + 1)]
                        dp_s = [D(0)] * (K_DP + 1)
                        for lc in range(2, K_DP + 1):
                            dp_s[lc] = max(CC.add(dp_s[nxt], ws_hi[lc]) for nxt in range(0, lc // 2 + 1))
                        S_hi = max(dp_s)

                        for m0_str in ["0.12", "0.14", "0.16", "0.18", "0.20"]:
                            m0 = D(m0_str)
                            rem = CF.subtract(CF.subtract(BUDGET, m0), m_hi)
                            if rem <= 0:
                                continue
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
                            cdfs = [None] * (K_DP + 1)
                            cdfs[0] = cdf0
                            cdfs[1] = cdf0
                            for lc in range(2, K_DP + 1):
                                M_lo = CF.divide(CF.multiply(rem, ws_lo[lc]), S_hi)
                                r = CC.divide(Es_low[lc], M_lo)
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
                            worst_surv_lo = min(cdfs[s][I] for s in range(K_DP + 1))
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
                        break
                if passed:
                    break
            if passed:
                local_boxes += 1
                if best_rat > local_max_rat:
                    local_max_rat = best_rat
                    local_worst = (label, str(a)[:8], str(b)[:8], str(best_rat)[:10])
            else:
                if b - a < D("0.0001"):
                    print(f"FAIL {label}: [{str(a)[:8]}, {str(b)[:8]}] best_rat={str(best_rat)[:10]}")
                    return False, best_rat, (label, str(a)[:8], str(b)[:8], str(best_rat)[:10])
                mid = (a + b) / D(2)
                stack.append((mid, b))
                stack.append((a, mid))
        return True, local_max_rat, (local_boxes, local_worst)

    total_boxes = 0
    global_max_rat = D(0)
    global_worst = None

    # Case 1: exact FULL Halving-Tree DP for ALL l = 2..79
    for l in range(2, 80):
        ok, mr, info = cert_exact_k_tree(f"l={l}", l, log2_lo(D(l)), l.bit_length())
        if not ok:
            return {"ok": False, "failed_at": info, "elapsed_s": round(time.monotonic() - t0, 2)}
        total_boxes += info[0]
        if mr > global_max_rat:
            global_max_rat = mr
            global_worst = info[1]
        if l in (2, 8, 16, 32, 64, 79):
            print(f"  full-tree l={l}: OK (cum boxes={total_boxes}, max_rat={str(global_max_rat)[:10]})")

    # Case 2: exact-depth Halving-Tree DP for ALL dyadic blocks [80..127] + J = 8..J0-1
    for J in range(7, J0):
        l_min_ov = 80 if J == 7 else None
        ok, mr, info = cert_dyadic_J(f"J={J}", J, l_min_override=l_min_ov)
        if not ok:
            return {"ok": False, "failed_at": info, "elapsed_s": round(time.monotonic() - t0, 2)}
        total_boxes += info[0]
        if mr > global_max_rat:
            global_max_rat = mr
            global_worst = info[1]
        if J in (7, 8, 9, 10, 12, 16, 20, 25, 30, 35, J0 - 1):
            lo_show = 80 if J == 7 else (1 << (J - 1))
            print(f"  J={J} (l in [{lo_show}, {(1 << J) - 1}]): OK ({info[0]} boxes, max_rat={str(mr)[:10]})")

    elapsed = round(time.monotonic() - t0, 2)
    res = {
        "ok": True,
        "K": "7",
        "K_ln_upper": "10.0989",
        "ratio_vs_bell_2023": "6.857",
        "float_free": True,
        "precision_digits": 60,
        "method": "exact_depth_full_halving_tree_dp_all_cases",
        "K_DP": K_DP,
        "L_tail": str(L_tail),
        "theta_tail": str(theta),
        "m0_tail": str(m0_tail),
        "C_prod_hi": str(C_prod)[:12],
        "S63_tail_hi": str(S63_tail)[:12],
        "log2_C_prod_hi": str(log2_C_hi)[:10],
        "x_slack_lo": str(x_slack)[:10],
        "J0": J0,
        "S0_exact_hi": str(S0_hi)[:10],
        "exact_full_tree_l_range": [2, 79],
        "dyadic_J7_l_range": [80, 127],
        "dyadic_J_range": [7, J0 - 1],
        "total_boxes": total_boxes,
        "max_pr_over_eps": str(global_max_rat)[:10],
        "worst_box": global_worst,
        "elapsed_s": elapsed,
    }
    out_path = Path(__file__).with_name("cert_pp_k7_fulltree_exact.json")
    out_path.write_text(json.dumps(res, indent=2) + "\n", encoding="utf-8")
    print("\nCERTIFIED K=7 FULL-TREE EXACT:", json.dumps(res, indent=2))
    return res


if __name__ == "__main__":
    certify_K7_fulltree_exact()
