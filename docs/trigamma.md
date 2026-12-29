# `mathri_trigamma_*`: binary64 `trigamma`

`trigamma(x) = ψ₁(x)`, the second derivative of `log Γ`, is the sum of `1/(x + n)²` over `n ≥ 0` (`Mathri.Special.Trigamma.psi1`). `mathri_trigamma_p0` is within an ulp for every finite `x > 0`, with no axiom. `±0` give `+∞` (the double pole, divide-by-zero), `0 < x ≤ 2^-512` overflows, and `+∞` gives `+0`. Negative arguments are not supported, as in binary32 ([trigammaf.md](trigammaf.md)): `x < 0`, `-∞` and NaN give NaN (GSL's `gsl_sf_psi_1` continues the function by reflection).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_psi_1` | (0, π/2] | 122 / 32.1 | 122 / 31.2 | 122 / 31.2 | 122 / 31.2 |
| | All (log-uniform) | 112 / 62.8 | 116 / 61.7 | 112 / 62.1 | 116 / 61.8 |
| Cephes `zeta` | (0, π/2] | 3234 / 3216 | 3296 / 3236 | 3266 / 3215 | 3281 / 3221 |
| | All (log-uniform) | 802 / 770 | 797 / 762 | 826 / 798 | 815 / 787 |
| pxfm `f_trigamma` | (0, π/2] | 148 / 78.8 | 148 / 78.7 | 148 / 78.7 | 148 / 78.8 |
| | All (log-uniform) | 86.1 / 33.7 | 86.2 / 33.5 | 86.1 / 33.6 | 86.2 / 33.6 |
| `mathri_trigamma_p0` | (0, π/2] | 52.6 / 20.2<br>(66.0 / 25.8) | 136 / 135<br>(152 / 154) | 136 / 135<br>(152 / 154) | 135 / 135<br>(153 / 154) |
| | All (log-uniform) | 37.5 / 24.6<br>(43.2 / 25.3) | 125 / 126<br>(130 / 132) | 125 / 126<br>(130 / 132) | 123 / 126<br>(130 / 132) |
| `mathri_trigamma_p0_x2` | (0, π/2] | 91.5 / 26.7<br>(102 / 33.6) | 176 / 89.5<br>(190 / 98.0) | 176 / 89.6<br>(189 / 98.0) | 176 / 89.8<br>(189 / 97.8) |
| | All (log-uniform) | 77.6 / 28.3<br>(88.7 / 29.4) | 166 / 83.1<br>(178 / 90.0) | 168 / 82.9<br>(179 / 90.1) | 168 / 83.4<br>(178 / 90.0) |
| `mathri_trigamma_p0_x4` | (0, π/2] | 149 / 25.1<br>(180 / 33.1) | 244 / 58.2<br>(274 / 66.0) | 243 / 58.2<br>(274 / 65.9) | 244 / 58.1<br>(276 / 66.8) |
| | All (log-uniform) | 149 / 31.4<br>(162 / 32.8) | 248 / 59.2<br>(268 / 63.9) | 248 / 59.1<br>(269 / 64.2) | 249 / 59.2<br>(269 / 64.1) |
| `mathri_trigamma_p0_x8` | (0, π/2] | 243 / 25.0<br>(292 / 32.2) | 348 / 42.3<br>(396 / 47.9) | 347 / 42.4<br>(394 / 48.0) | 348 / 42.4<br>(395 / 48.0) |
| | All (log-uniform) | 282 / 33.1<br>(296 / 35.0) | 395 / 48.5<br>(413 / 50.4) | 395 / 48.5<br>(414 / 50.4) | 397 / 48.9<br>(414 / 50.4) |

## The program

`Mathri/Special/Trigamma/F64/Fn.lean`, one text with FMA or without:

    1 ≤ x < 16           ψ₁(c + z), c the center of the interval of x, z = x - c exact
    2^-30 ≤ x < 1        ψ₁(1 + x) by the same table, plus 1/x² as a pair
    16 ≤ x < 2^60        q + q²·(1/2 + q·(1/6 - q²/30 + q⁴/42 - …)) + q·(1 - q·x), q = 1/x rounded
    otherwise, out of line:
      x ≥ 2^60           1/x
      2^-512 < x < 2^-30 1/x², from x scaled into [1/2, 1)
      the overflow and the ends

* The table has 16 intervals to each binade of `[1, 16)`, with the layout of that of `digamma` ([digamma.md](digamma.md)) and the same kernel. For `ψ₁(1 + x)` the row is that of `1 + x` rounded, and `z = x - (c - 1)`.
* `1/x²` is `q² + (2e·q² + the error of q²)` with the remainder `e = 1 - q·x` (`Mathri/Special/F64/InvPair.lean`), within `2^-98` relatively.
* Between `2^-30` and `1` the two pairs are added by TwoSum. The table's pair is within `2^-53` of `ψ₁(1 + x)`, which is at most `4/9` of the sum.
* In the scaled range the result is scaled back by one multiplication, which rounds only where the result is beyond the finite range.

## The proof

There is no axiom.

* `ψ₁(a)` is within `15/a^17` of the partial sum of its asymptotic series up to `1/a^17` (`psi1_ser` in `Mathri/Special/Trigamma/Ser.lean`).
* A row is checked by the Taylor polynomial at its center, whose coefficients are Hurwitz zeta values enclosed in integers (`Mathri/Special/Trigamma/{Tay,F64/Row}.lean`, the checks in `F64/Cert`).
* The errors of the series are bounded relatively to `1/x` with `Mathri.IR.SL` (`F64/Big.lean`), the other parts in `F64/Parts.lean`.

`tools/gen_trigamma.py` writes the table and the data of the checks.

## Tests

`tests/ext_trigamma64.c` compares with the defining sum over 40 terms and the asymptotic series at `x + 40` in MPFR, on random inputs of every magnitude, around the powers of two and the bounds of the table's intervals, and at the ends.
