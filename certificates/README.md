# Numerical certificates

Run both commands in this directory with Python 3. No packages, network
access or external data files are needed. Leave assertions enabled.

```sh
python3 -I certify.py
python3 -I independent.py
```

## What is checked

`certify.py` encloses logarithms by a rational series with a tail bound
and rounds interval endpoints outwards on a grid of spacing $2^{-320}$.
It contains all input data, including the eight weights in `mixed_table`
and the 26 weights in `part_A_r4`. It always runs every section, even
if the selected [edition](../paper/SWITCHES.md) omits the comparison or
presents the corresponding argument as a remark.

| Section | Paper | Check |
|---|---|---|
| A.1–A.4 | Theorem 1.1, Table 1 and Appendix A | Digit identities, decoding, entropy and noise bounds, limiting profile and rate |
| A.5 | Proposition or Remark 8.1 | Numerical margins for (A1) and the class conditions |
| A.6 | Remark 8.2 | Value for the 26-letter variant only. Its decoding argument is outside the claim. |
| B | Theorem or Remark 1.2 | Constants in the character argument and positivity of Ψ(1/5) |
| C | Theorem 1.3(a) or Remark 1.4 | Tangent-plane estimates, transfer margin and 292/171 |
| D.1–D.3 | Theorem 1.3(b) or 1.3(i)–(iii) | Gaussian estimates and all three profile bounds |

`independent.py` recomputes the main rate from a separate transcription of
Table 1. It derives the target digit from the two lifted digits and counts
integer frequencies. It works in nats, enclosing each correctly rounded
`Decimal.ln` of an integer between its two neighbours, then using exact
fractions. The common change of entropy units cancels in the rate. Neither
program uses binary floating point. The checks cover numerical steps only.
The paper and Lean development address the existence of the graphs.

## Expected output

The detailed interval log from `certify.py` ends with

```text
All 127 checks passed.
```

The complete output of `independent.py` is

```text
Table 1: 8 masses, 16 digit cases, decoding inequalities passed.
M_* = s_*, D_* > M_*, 2 M_* > J_*.
Phi_* in [1.699226404943128216624463, 1.699226404943128216624464]
PASS: Phi_* - 1.699226404943128 > 2.1e-16.
```
