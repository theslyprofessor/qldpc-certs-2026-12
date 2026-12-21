# Sparse Weight-6 / Weight-8 qLDPC Code Certification Suite (2026-12)

Exact zero-float C99 certification suite for 25 abelian two-block group-algebra (2BGA / bivariate bicycle) quantum LDPC (qLDPC) CSS codes of check weight `w = 6` and `w = 8` (`n <= 180`).

Every code in `certificates.json` is independently reconstructed from its algebraic group specification `(G, A, B)` and verified by a standalone zero-float GF(2) Branch-and-Bound solver (`certify_codes.c`):

- Orthogonality `H_X H_Z^T = 0 (mod 2)` and exact row weights (`w = 6` or `w = 8`).
- Exact logical dimension `k` via GF(2) rank.
- Exact Tanner graph girth and 4-cycle counts (`c4`) for both `H_X` and `H_Z`.
- Exact distances `d_X` and `d_Z` proved by exhaustive UNSAT for all non-trivial logical operators of weight `< d`, plus explicit weight-`d` logical witnesses checked directly against raw `H_X` and `H_Z`.
- Symmetry/automorphism check (`aut=1`) and two planted-error negative controls (`NC1`: single-bit flip rejected; `NC2`: false `d + 1` claim caught).

## Headline Weight-8 Girth-6 (`c4 = 0`) Record Codes

All codes below have check weight `w = 8`, Tanner girth `6` (`c4 = 0`, zero 4-cycles in both `H_X` and `H_Z`), and exact certified distances `d_X = d_Z = d`:

| Label | Group | `[[n, k, d]]` | `k d^2 / n` | Rate `k/n` | Girth (`c4`) | Generators `A` | Generators `B` |
|---|---|---|---:|---:|---|---|---|
| `W8-Z6xZ14-168` | `Z6 x Z14` | `[[168, 20, 14]]` | **23.33** | 0.1190 | 6 (0) | `[0, 74, 33, 45]` | `[0, 25, 50, 23]` |
| `W8-Z89-178` | `Z89` | `[[178, 24, 13]]` | **22.79** | 0.1348 | 6 (0) | `[0, 23, 28, 78]` | `[0, 2, 20, 85]` |
| `W8-Z6xZ15-180` | `Z6 x Z15` | `[[180, 20, 14]]` | **21.78** | 0.1111 | 6 (0) | `[0, 52, 88, 73]` | `[0, 9, 50, 51]` |
| `W8-Z85-170` | `Z85` | `[[170, 18, 14]]` | **20.75** | 0.1059 | 6 (0) | `[0, 13, 34, 38]` | `[0, 83, 20, 37]` |
| `W8-Z63-126` | `Z63` | `[[126, 18, 12]]` | **20.57** | 0.1429 | 6 (0) | `[0, 6, 32, 35]` | `[0, 25, 39, 52]` |
| `W8-Z6xZ10-120` | `Z6 x Z10` | `[[120, 16, 12]]` | **19.20** | 0.1333 | 6 (0) | `[0, 18, 10, 42]` | `[0, 24, 43, 23]` |
| `W8-Z3xZ4xZ6-144` | `Z3 x Z4 x Z6` | `[[144, 14, 14]]` | **19.06** | 0.0972 | 6 (0) | `[0, 49, 7, 50]` | `[0, 10, 36, 47]` |
| `W8-Z63-126d13` | `Z63` | `[[126, 14, 13]]` | **18.78** | 0.1111 | 6 (0) | `[0, 29, 40, 4]` | `[0, 42, 49, 44]` |
| `W8-Z8xZ8-128` | `Z8 x Z8` | `[[128, 12, 14]]` | **18.38** | 0.0938 | 6 (0) | `[0, 31, 19, 6]` | `[0, 15, 18, 23]` |
| `W8-Z51-102` | `Z51` | `[[102, 22, 9]]` | **17.47** | 0.2157 | 6 (0) | `[0, 3, 28, 43]` | `[0, 2, 9, 41]` |
| `W8-Z42-84` | `Z42` | `[[84, 12, 10]]` | **14.29** | 0.1429 | 6 (0) | `[0, 1, 3, 13]` | `[0, 4, 19, 24]` |

These girth-6 `w = 8` codes surpass both the IBM *Nature* (2024) Gross benchmark (`[[144, 12, 12]]`, `w = 6`, `kd^2/n = 12.00`) and the Lu-Yang-Guo (Sep 2026, `arXiv:2609.06572`) `w = 8` census benchmarks (`kd^2/n = 12.44` / `11.11`).

Three additional girth-4 (`c4 > 0`) weight-8 codes are also included and certified in `certificates.json` (`W8-Z73-146` `[[146, 20, 12]]`, `W8-Z4xZ14-112` `[[112, 14, 12]]`, `W8-Z6xZ8-96` `[[96, 10, 12]]`).

## Weight-6 Honest Assessment (`w = 6, n <= 180`)

At check weight `w = 6` and block length `n <= 180`, our search **did not beat** the IBM *Nature* (2024) Gross code (`[[144, 12, 12]]`, `kd^2/n = 12.00`). We recovered `kd^2/n = 12.00` (`W6-Z6xZ12-144`, `[[144, 12, 12]]`, girth 6) and improved on smaller IBM `w = 6` benchmarks (`IBM-72` `6.00`, `IBM-90` `8.89`, `IBM-108` `7.41`) with:

- `W6-Z28-56`: `[[56, 6, 8]]`, `kd^2/n = 6.86`, girth 6
- `W6-Z3xZ12-72`: `[[72, 8, 8]]`, `kd^2/n = 7.11`, girth 6
- `W6-Z49-98`: `[[98, 6, 12]]`, `kd^2/n = 8.82`, girth 6
- `W6-Z60-120`: `[[120, 8, 12]]`, `kd^2/n = 9.60`, girth 6
- `W6-Z63-126a`: `[[126, 12, 10]]`, `kd^2/n = 9.52`, girth 6
- `W6-Z63-126b`: `[[126, 6, 14]]`, `kd^2/n = 9.33`, girth 6

## One-Command Reproduction

Requires only a C99 compiler (`cc` / `clang` / `gcc`). Zero external dependencies, zero floating-point operations in the certification logic.

```bash
cc -O3 certify_codes.c -o certify_codes && ./certify_codes
```

This independently verifies all 25 codes (4 IBM references + 7 weight-6 + 14 weight-8), confirms `25/25 CERTIFIED` and `25/25 NC1=1 NC2=1`, and regenerates `certificates.json` in ~55 seconds on Apple Silicon.

## Repository Contents

- `certify_codes.c`: Standalone zero-float C99 exact GF(2) Branch-and-Bound verifier and negative-control suite.
- `certificates.json`: Machine-readable exact certificates for all 25 codes (`d_X`, `d_Z`, logical witnesses, girth, `c4`, generators `A, B`, proof node counts, NC1/NC2 flags).
- `certification_report.txt`: Full verification table from `./certify_codes`.
- `CITATION.cff` / `LICENSE`: MIT license and citation metadata.
