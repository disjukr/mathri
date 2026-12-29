# `mathri_expint_e1_*`: `expint_e1` in binary64

`expint_e1 x = E₁(x) = ∫ₓ^∞ e^(-t)/t dt` for `x > 0` (`Mathri.Special.ExpintE1.expintE1R`), about `-γ - ln x` near `0` and
`e^(-x)/x` for large `x`. The binary32 functions are in [expint_e1f.md](expint_e1f.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_expint_E1` | (0, π/2] | 216 / 89.0 | 216 / 88.9 | 216 / 89.0 | 215 / 88.8 |
| | All (log-uniform) | 96.6 / 50.6 | 96.9 / 50.5 | 97.0 / 50.4 | 96.7 / 50.5 |
| Cephes `expn` | (0, π/2] | 675 / 645 | 682 / 647 | 682 / 645 | 682 / 647 |
| | All (log-uniform) | 76.8 / 56.2 | 76.6 / 53.4 | 76.8 / 54.0 | 77.0 / 54.1 |
| `mathri_expint_e1_p0` | (0, π/2] | 50.1 / 13.5<br>(64.9 / 18.5) | 130 / 130<br>(144 / 144) | 130 / 129<br>(144 / 145) | 130 / 130<br>(145 / 145) |
| | All (log-uniform) | 43.2 / 23.7<br>(54.3 / 29.9) | 135 / 136<br>(147 / 147) | 135 / 135<br>(147 / 147) | 135 / 135<br>(148 / 147) |
| `mathri_expint_e1_p0_x2` | (0, π/2] | 78.8 / 18.4<br>(90.4 / 23.4) | 163 / 82.9<br>(171 / 88.9) | 163 / 82.8<br>(171 / 88.8) | 163 / 82.9<br>(171 / 88.9) |
| | All (log-uniform) | 87.1 / 24.2<br>(96.5 / 29.3) | 174 / 88.7<br>(185 / 93.7) | 174 / 88.6<br>(185 / 93.9) | 174 / 88.7<br>(185 / 93.8) |
| `mathri_expint_e1_p0_x4` | (0, π/2] | 134 / 22.1<br>(158 / 27.2) | 227 / 54.5<br>(246 / 59.5) | 227 / 54.5<br>(247 / 59.6) | 227 / 54.5<br>(247 / 59.6) |
| | All (log-uniform) | 144 / 29.5<br>(165 / 35.5) | 243 / 58.1<br>(263 / 63.3) | 244 / 58.1<br>(263 / 63.5) | 244 / 58.1<br>(263 / 63.5) |
| `mathri_expint_e1_p0_x8` | (0, π/2] | 219 / 22.7<br>(270 / 29.9) | 317 / 38.7<br>(375 / 45.5) | 317 / 38.7<br>(373 / 45.5) | 317 / 38.8<br>(373 / 45.4) |
| | All (log-uniform) | 266 / 31.7<br>(321 / 38.5) | 375 / 45.7<br>(424 / 52.0) | 375 / 45.9<br>(425 / 52.0) | 375 / 45.8<br>(424 / 52.0) |

## What it promises

`mathri_expint_e1_p0` is within an ulp for every finite binary64 `x > 0`, subnormal `x` and results included
(`Mathri.Special.ExpintE1.F64.P0.Gen.p0`). `±0` give `+∞`, `+∞` gives `+0`, `x < 0`, where `E₁` is not real, and NaN give
NaN. Every name `mathri_expint_e1_p0`, `_p1`, … runs it. The proof is for round-to-nearest, and uses no axiom but Lean's
three. There is no `_cr` or `_in` version: the hard cases have not been searched.

## The program

`E₁(x) = -Ei(-x)`: the program is that of `mathri_expint_p0` for a negative argument, with the same table
([expint.md](expint.md)):

    2^-1022 ≤ x < 1/4    -(γ + log x - x + x²·q(-x))
    1/4 ≤ x < 4          the row of x, 16 to a binade
    4 ≤ x < 740          h(1/x)/x·e^(-x)
    otherwise            out of line: subnormal x, 0, x ≥ 740, where E₁(x) < 2^-1074, x < 0, infinities, NaN

The proof is that of [expint.md](expint.md).

## Tests

`tests/ext_expint_e164.c` compares the function and its SPMD versions with MPFR on random inputs and at the ends of the
program's ranges (`tools/check_ext.py`).
