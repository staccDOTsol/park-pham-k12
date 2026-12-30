# Changelog

## 2026-12-30 — Bind the K = 7 exact-depth ledger to CI

- Added the seventh generator and certificate to the contract. The
  [gate](ci/verify.py) requires deterministic regeneration, independent
  numerical replay and rejection of corrupted data.
- Replaced the elapsed-time summary with a [ledger](cert_pp_k7_fulltree_exact.json)
  of 1,392 finite intervals and witnesses across 109 groups. The
  largest upper ratio is 0.998999986. The partition still uses individual
  ranks 2…79, the group 80…127 and bit lengths 8…37. The rank tail
  starts at bit length 38.
- Corrected the continuous x cutoff to allow for rounding the attempt
  count down. The grouped recurrence now maximizes low-rank failure at
  each remaining time before applying higher-level delays. The reported
  ratio bounds use upward rounding.
- Added the integer threshold `9979 ≤ 264 d` for `d ≥ 38` in
  [ParkPhamK7.lean](ParkPhamK7.lean) alongside the separate
  `ceil(log₂ l) ≥ 43` result. The [K = 7 report](REPORT_K7.md) explains
  the two depth conventions. The [README](README.md) limits the Bell
  comparison to the base-two coefficients.

## 2026-12-30 — Initial K = 7 exact-depth calculation

Commit `c2a0c36` added `certify_pp_k7_fulltree_exact.py` and
`cert_pp_k7_fulltree_exact.json` without a companion contract entry.
Its summary reported 2,375 boxes but omitted their witnesses and
truncated decimals. Those figures do not establish upper bounds.
The subsequent ledger supersedes that summary.

## 2026-12-30 — P0 certificate and CI backfill

Six generators emitted deterministic ledgers on stdout. The five
adaptive profiles included all legal successors and took the worst
low continuation before high-level delays. The K = 12 kernel proof
covered the full finite domain. The pinned gate checked the compiled
theorem inventory, parameters, products and numerical replay.
See the [P0 report](P0_FIX_RESULT.md) for that revision.

## 2026-12-29 — Earlier revisions

These entries describe the original files. The current [coverage
proof](COVERAGE.md) and [reports](README.md) supersede the earlier
partitions, bounds and verification claims. Times are UTC.

| Time | Change |
|---|---|
| 16:33 | Added `certify_pp_k8_fulltree.py` and its summary (909 boxes). Recorded the limitation of the earlier K = 7 greedy-path calculation. |
| 15:25 | Moved the Sponsors link to the top of the README. |
| 15:23 | Added GitHub Sponsors funding configuration and README link. |
| 15:16 | Corrected the Tran–Vu citation to [arXiv:2303.02144](https://arxiv.org/abs/2303.02144). |
| 15:12 | Added the original K = 7 tree calculation (6,630 boxes), report and `ParkPhamK7.lean`. |
| 14:01 | Added `ParkPhamK8.lean` with the legal-path product induction and arithmetic bounds. |
| 13:59 | Added the first K = 8 tree calculation (1,133 boxes) and report. |
| 13:53 | Added the K = 9 calculation (1,308 boxes), report and `ParkPhamK9.lean`. |
| 09:48 | Added `ParkPhamK10.lean` with an initial threshold of J ≥ 24 (`aa7ea88`). |
| 09:46 | Added the K = 10 calculation (557 boxes) and report (`b099bcb`). |
| 09:40 | Added `ParkPhamK12.lean`. |
| 09:35 | Published the K = 12 sampling argument, calculation and report. |
