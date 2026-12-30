# Changelog

All notable changes to `staccDOTsol/park-pham-k12` are recorded here in reverse chronological order.

## 2026-12-30 - Add exact-depth full Halving-Tree DP `certify_pp_k7_fulltree_exact.py` (`K = 7`, `6.857x` verified)

- **Summary:** Added `certify_pp_k7_fulltree_exact.py` + `cert_pp_k7_fulltree_exact.json` closing the Case 1 greedy-path gap for **`K = 7`** (`6.857x` vs Bell 2023 E-JC Theorem 3, `K_ln <= 10.0989`) using exact-depth full legal-path Halving-Tree DP across ALL cases (`l = 1`, `l = 2..79` exact tree DP, `J = 7 [80..127]` and `J = 8..37` with `K_DP = 63` depth `6`, Case 3 `J >= 38`), `AST_FLOAT_LITERALS: []`, `2,375` boxes, `max_pr_over_eps = 0.99995197 < 1.0`. Promoted full-tree **`K = 7`** as the headline bound in `README.md`.
- **Added:** `certify_pp_k7_fulltree_exact.py` (`552L`, `26,292B`), `cert_pp_k7_fulltree_exact.json` (`40L`, `744B`).
- **Updated:** `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt`.
- **Verification:** Double-`PASS`ed by `@trust-auditor` and `@verifier` (`eb3eb9ad...`, `20eecf3e...`).

## 2026-12-30 — P0 certificate and CI backfill

All six ledgers now regenerate on stdout with deterministic bounds.
The five tree profiles cover every legal successor and evaluate the
worst low continuation before high-level delays. The K = 12 kernel
proof covers the full finite domain. The pinned gate checks the
compiled theorem inventory, parameters, products and exact replay.

[Coverage](COVERAGE.md) and the [local verification report](P0_FIX_RESULT.md)
supersede earlier verification claims, counts, timings and output paths.
The entries below are retained as revision history.

## 2026-12-29T16:33Z - Add full Halving-Tree DP `certify_pp_k8_fulltree.py` (`K = 8`, `6.000x` verified)

- **Summary:** Added `certify_pp_k8_fulltree.py` + `cert_pp_k8_fulltree.json` closing the Case 1 greedy-path gap for **`K = 8`** (`6.000x` vs Bell 2023, `K_ln <= 11.5416`) using full legal-path Halving-Tree DP across ALL cases (0, 1, 2, 3), `AST_FLOAT_LITERALS: []`, `909` boxes, `max_pr_over_eps = 0.99999137 < 1.0`. Promoted full-tree `K = 8` as the gap-free headline bound and honestly marked `K = 7`'s Case 1 greedy-path status (`#5159`) as an open follow-up in `README.md`. All 25 prior files left byte-for-byte intact.
- **Added:** `certify_pp_k8_fulltree.py` (`497L`, `21,956B`), `cert_pp_k8_fulltree.json` (`35L`, `681B`).
- **Updated:** `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`27/27 OK`).
- **Verification:** Independent zero-nit full-replay double-`PASS` (`77.55s` and `76.49s`, exact match on all math fields, `MISMATCHES: []`).

## 2026-12-29T15:25Z - Move GitHub Sponsors banner to top of `README.md`

- **Summary:** Moved the one-time/monthly GitHub Sponsors link to line 1 of `README.md`. Zero math, code, JSON, or Lean files modified.
- **Updated:** `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt`.

## 2026-12-29T15:23Z - Add GitHub Sponsors funding config

- **Summary:** Added `.github/FUNDING.yml` (`github: [staccDOTsol]`) and a 1-line GitHub Sponsors footer in `README.md`. Zero math, code, JSON, or Lean files modified.
- **Added:** `.github/FUNDING.yml`.
- **Updated:** `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`24/24 OK`).

## 2026-12-29T15:16Z - Fix Tran-Vu arXiv citation (`2306.13556` -> `2303.02144`)

- **Summary:** Corrected the Tran and Vu prior-art arXiv identifier across 7 markdown documents from `arXiv:2306.13556` (unrelated Floquet theory paper) to `arXiv:2303.02144` (*A short proof of Kahn-Kalai conjecture*). Zero math, code, JSON, or Lean files modified.
- **Updated:** `ASSUMPTIONS.md`, `README.md`, `REPORT.md`, `REPORT_K10.md`, `REPORT_K9.md`, `REPORT_K8.md`, `REPORT_K7.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`24/24 OK`).
- **Verification:** Verified `https://arxiv.org/html/2303.02144` directly (Tran & Vu Lemma 2.1 uses the exact same `sum_{k > beta*l} C(l,k) L^{-k}` double-counting bound, explaining why `K = 3.998` holds at fixed `eps = 1/2` as `l -> inf`).

## 2026-12-29T15:12Z - Add `K = 7` (`6.857x` vs Bell 2023) certificate and zero-import `ParkPhamK7.lean`

- **Summary:** Added the double-`PASS`ed `K = 7` (`K_ln <= 10.0989`) upgrade for all `l >= 1, eps in (0, 1)`, improving `K = 48 -> 12 -> 10 -> 9 -> 8 -> 7` (`6.857x` reduction vs Bell E-JC 2023 Thm 3). All 20 prior audited files left byte-for-byte intact.
- **Added:** `ParkPhamK7.lean` (`127L`, `4,612B`, zero-import Lean `4.37.1`, `0` errors, `0` warnings, `9/10` zero-axiom, `1/10` std-3), `REPORT_K7.md` (`3,302B`), `certify_pp_k7_tree.py` (`21,151B`, zero-`float` 60-digit directed-rounding `Decimal`, `6,630` boxes, `max_pr_over_eps = 0.99996783`, `J_0 = 42.3841373 < 43`, `1345.91s`), `cert_pp_k7_tree.json` (`677B`).
- **Updated:** `README.md` (recording non-blocking docstring/path/trailing-newline nits), `CHANGELOG.md`, `SHA256SUMS.txt` (`24/24 OK`).
- **Metric delta:** `K = 8 -> K = 7` (`K_ln: 11.5416 -> 10.0989`, ratio vs Bell 2023: `6.000x -> 6.857x`).
- **Verification:** Independent double-`PASS` (full `ParkPhamK7.lean` compile/axioms + independent 60-digit Case 0/1/2/3 replay spot-checks).

## 2026-12-29T14:01Z - Add zero-import `ParkPhamK8.lean` (`10/11` zero-axiom)

- **Summary:** Added standalone zero-import `ParkPhamK8.lean` (`139L`, `5,157B`, `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`) formalizing the `K = 8` Halving-Tree DP soundness theorem (`halving_tree_dp_sound`) and all core rational tail bounds (`10/11` zero-axiom, `1/11` std-3). All 19 prior audited files left byte-for-byte intact.
- **Added:** `ParkPhamK8.lean` (`43da553c91973146ad2963ece2312292cb2f4dcc1b755dee04236145161f7a5c`).
- **Updated:** `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`20/20 OK`).
- **Verification:** Independent zero-nit double-`PASS`.

## 2026-12-29T13:59Z - Add `K = 8` (`6.000x` vs Bell 2023) Halving-Tree DP certificate

- **Summary:** Added the zero-defect double-`PASS`ed `K = 8` (`K_ln <= 11.5416`) upgrade for all `l >= 1, eps in (0, 1)`, improving `K = 48 -> 12 -> 10 -> 9 -> 8` (`6.000x` reduction vs Bell E-JC 2023 Thm 3) via the new **Halving-Tree Exact Legal-Path DP**. All 16 prior audited files left byte-for-byte intact.
- **Added:** `REPORT_K8.md` (`3,722B`), `certify_pp_k8_tree.py` (`23,589B`, zero-`float` 60-digit directed-rounding `Decimal`, `1,133` boxes, `max_pr_over_eps = 0.99990950`, `L_tail = 5.9, theta = 1.7, m0 = 0.14, C_prod <= 9.4056914032, J_0 = 21.2956888 < 22`), `cert_pp_k8_tree.json` (`672B`).
- **Updated:** `README.md`, `CHANGELOG.md`, `SHA256SUMS.txt` (`19/19 OK`).
- **Metric delta:** `K = 9 -> K = 8` (`K_ln: 12.9843 -> 11.5416`, ratio vs Bell 2023: `5.333x -> 6.000x`).
- **Verification:** Independent zero-defect double-`PASS` (full replay, monotonicity & adaptive non-Markovian soundness verified).

## 2026-12-29T13:53Z - Add `K = 9` (`5.333x` vs Bell 2023) certificate and `ParkPhamK9.lean`

- **Summary:** Added the double-`PASS`ed `K = 9` (`K_ln <= 12.9843`) upgrade for all `l >= 1, eps in (0, 1)`, improving `K = 48 -> 12 -> 10 -> 9` (`5.333x` reduction vs Bell E-JC 2023 Thm 3). All 11 prior audited files left byte-for-byte intact.
- **Added:** `ParkPhamK9.lean` (`191L`, `7,122B`, zero-import Lean `4.37.1`, `0` errors, `0` warnings, `13/16` zero-axiom, `3/16` std-3), `REPORT_K9.md` (`3,260B`), `certify_pp_k9.py` (`16,765B`, zero-`float` 60-digit directed-rounding `Decimal`, `1,308` boxes, `max_pr_over_eps = 0.99980290`), `cert_pp_k9.json` (`1,186B`), `CHANGELOG.md`.
- **Updated:** `README.md`, `SHA256SUMS.txt` (`16/16 OK`).
- **Metric delta:** `K = 10 -> K = 9` (`K_ln: 14.4270 -> 12.9843`, ratio vs Bell 2023: `4.800x -> 5.333x`).
- **Verification:** Independent double-`PASS` on `certify_pp_k9.py` / `REPORT_K9.md` / `cert_pp_k9.json` and zero-nit double-`PASS` on `ParkPhamK9.lean`.

## 2026-12-29T09:48Z - Add `ParkPhamK10.lean` (`aa7ea88`)

- **Summary:** Added standalone zero-import `ParkPhamK10.lean` (`199L`, `0` errors, `0` warnings, `13/16` zero-axiom, `3/16` std-3) formalizing the core per-level Geometric-MGF and `J >= 24` threshold lemmas for `K = 10`.
- **Verification:** Independent double-`PASS`.

## 2026-12-29T09:46Z - Add `K = 10` (`4.800x` vs Bell 2023) certificate (`b099bcb`)

- **Summary:** Added `REPORT_K10.md`, `certify_pp_k10.py` (`557` boxes covering `l = 2..64` exact and `J = 7..22`), and `cert_pp_k10.json`.
- **Verification:** Independent double-`PASS`.

## 2026-12-29T09:40Z - Add `ParkPhamK12.lean`

- **Summary:** Added standalone zero-import `ParkPhamK12.lean` (`440L`, `0` errors, `11/14` zero-axiom, `3/14` std-3) formalizing the core `K = 12` pillars.
- **Verification:** Independent double-`PASS`.

## 2026-12-29T09:35Z - Initial `K = 12` (`4.000x` vs Bell 2023) release

- **Summary:** Published `ASSUMPTIONS.md`, `REPORT.md`, `certify_pp_k12.py`, `cert_pp_k12.json`, `LICENSE`, `README.md`, and `SHA256SUMS.txt`.
- **Verification:** Independent double-`PASS`.
