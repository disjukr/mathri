# `mathri_beta_*`: binary64 `beta`

`beta(a, b) = B(a, b) = Γ(a)Γ(b)/Γ(a + b)`. `mathri_beta_p0` is within an ulp for all finite positive `a` and `b`, with no axiom. It is `+∞` only where a value within an ulp of `B(a, b)` is beyond the largest finite binary64. The special inputs are those of `betaf` ([beta.md](beta.md)): a zero of either sign gives `+∞` with a zero or a finite positive argument, `+∞` gives `+0` with `+∞` or a finite positive argument. A negative argument, `-∞`, a zero with `+∞`, and NaN give NaN (SciPy and Cephes continue the function to negative arguments). C++17's `std::beta` is this function.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| GSL `gsl_sf_beta` | (0, π/2]² | 327 / 194 | 322 / 192 | 329 / 196 | 322 / 194 |
| | All (log-uniform) | 228 / 134 | 203 / 118 | 238 / 162 | 228 / 133 |
| Cephes `beta` | (0, π/2]² | 147 / 135 | 145 / 131 | 145 / 131 | 145 / 131 |
| | All (log-uniform) | 220 / 162 | 218 / 161 | 193 / 163 | 177 / 148 |
| pxfm `f_beta` | (0, π/2]² | 236 / 120 | 236 / 120 | 236 / 120 | 236 / 120 |
| | All (log-uniform) | 302 / 171 | 302 / 172 | 302 / 171 | 302 / 171 |
| `mathri_beta_p0` | (0, π/2]² | 146 / 71.7<br>(207 / 114) | 241 / 245<br>(308 / 311) | 243 / 246<br>(307 / 310) | 242 / 245<br>(307 / 309) |
| | All (log-uniform) | 55.1 / 22.1<br>(70.2 / 28.6) | 135 / 137<br>(156 / 157) | 137 / 138<br>(154 / 156) | 135 / 137<br>(154 / 156) |
| `mathri_beta_p0_x2` | (0, π/2]² | 241 / 80.1<br>(292 / 101) | 332 / 167<br>(386 / 193) | 335 / 168<br>(383 / 193) | 332 / 167<br>(384 / 193) |
| | All (log-uniform) | 93.0 / 26.4<br>(113 / 32.9) | 176 / 88.6<br>(204 / 101) | 179 / 89.4<br>(203 / 102) | 176 / 88.5<br>(201 / 100) |
| `mathri_beta_p0_x4` | (0, π/2]² | 346 / 68.0<br>(438 / 92.0) | 443 / 108<br>(534 / 133) | 444 / 109<br>(534 / 132) | 443 / 108<br>(534 / 132) |
| | All (log-uniform) | 171 / 35.1<br>(203 / 40.9) | 276 / 65.9<br>(310 / 76.0) | 276 / 66.7<br>(310 / 75.2) | 280 / 67.0<br>(310 / 75.4) |
| `mathri_beta_p0_x8` | (0, π/2]² | 577 / 66.8<br>(783 / 93.0) | 692 / 86.0<br>(908 / 113) | 692 / 86.4<br>(906 / 112) | 696 / 86.5<br>(906 / 112) |
| | All (log-uniform) | 372 / 44.3<br>(428 / 50.9) | 494 / 61.4<br>(563 / 69.9) | 494 / 61.6<br>(563 / 69.6) | 493 / 61.4<br>(562 / 69.4) |

## The program

`Mathri/Special/Beta/F64/Fn.lean`, one text with FMA or without. The arguments are exchanged so that `a ≥ b`:

    2^-70 ≤ b < 2^11     e^(h + l), h + l = log B(a, b) as a pair
    b < 2^-70            1/a + 1/b                                   out of line
    2^11 ≤ b             +0

The pair `h + l` (`lPairIR` in `F64/IRPair.lean`) is also that of `lbeta` ([lbeta.md](lbeta.md)). It is `V`, less `log(ab/(a + b))` for `a < 1` and less `log b` for `b < 1 ≤ a`, so that every `log Γ` is taken at `1` or above:

    a < 16      V = log Γ(a) + log Γ(b) - log Γ(a + b)
    16 ≤ a      V = log Γ(b) - b·log(a + b) + (b + (a - 1/2)·log(a/(a + b))) + μ(1/a) - μ(1/(a + b))

with `x + 1` for an argument `x` of `log Γ` below 1 (all three for `a < 1`).

* `log Γ` below 32 is a table of 16 intervals to each binade, with a double-double value at the center `c` and a polynomial of `x - c`, which is exact. The row also gives the slope, for the rounding error of `a + b`.
* `log Γ(b)` from 16 on is Stirling's series; `μ` is the sum of its corrections `1/(12x) - 1/(360x³) + …`.
* `b + (a - 1/2)·log(a/(a + b))` cancels for a small `b/a`: up to `5/256` it is a series in `b/a`, above that it is computed in pairs.
* The logarithms are pairs from the fast path of `pow` ([pow.md](pow.md)), and the exponential of the pair is the one of `sech`. The result is computed `2^200` times too large and scaled back by one multiplication, which rounds only where the result is subnormal.

The table has 1280 words, filled with zeros to 2048 (16 KB), because the tables of the generated C are indexed modulo a power of two. The program also reads the tables of the logarithm and of the exponential, which other functions share.

## The proof

There is no axiom. An error of the pair `h + l` is a relative error of the result; the proof keeps it below `0.74·2^-54·max(1, |log B|/746)`, and the last rounding has the rest of the ulp.

* Every pair carries the value it stands for, a bound of its error and one of its size (`Ap` in `Mathri/Special/F64/PairSum.lean`), and each operation has one lemma about them.
* A row is checked by the Taylor polynomial of `log Γ` at its center, whose coefficients are Hurwitz zeta values enclosed in integers (`F64/Row.lean`, the checks in `F64/Cert`).
* `|log Γ(x) - Stirling's series|` for `x ≥ 16` is `lG_stir` (`F64/Real.lean`).
* For `b ≥ 2^11`, `log B(a, b) ≤ -746`, below the least subnormal (`lB_low` in `F64/Bounds.lean`). For `b < 2^-70`, `B(a, b) = (1/a + 1/b)·e^t` with `|t| ≤ 0.7·2^-60` (`lB_tiny`).

`tools/gen_beta64.py` writes the table and the data of the checks.

## Tests

`tests/ext_beta64.c` compares with the exponential of the difference of MPFR's `log Γ`, in the four rounding modes and in either order of the arguments, on random pairs of every magnitude, around the bounds of the program's parts, around the overflow and the underflow, and at the ends.
