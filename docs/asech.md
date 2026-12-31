# `mathri_asechf_*` and `mathri_asech_*`

`asech(x) = acosh(1/x)` on `(0, 1]`: `1` gives `+0`; the pole `0` gives `+∞` (division by zero) for both signs of
the zero, as `log` gives `-∞`; every other input gives NaN (invalid, but for a NaN).

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_asechf_p0` | within 1 ulp | `Mathri.Special.Asech.F32.P0.Gen.certified` |
| `mathri_asech_p0` | within 1 ulp | `Mathri.Special.Asech.F64.P0.Gen.certified` |
| `mathri_asech_p3` (work version) | within 8 ulp | `Mathri.Special.Asech.F64.P3.Gen.certified` |

No axiom, no FMA: one program serves both ladders.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_asech_p0` | (0, 1] | 119 / 43.7<br>(119 / 43.7) | 205 / 206<br>(204 / 206) | 205 / 206<br>(204 / 206) | 204 / 206<br>(205 / 206) |
| | All (log-uniform) | 108 / 39.5<br>(108 / 39.4) | 192 / 192<br>(192 / 193) | 192 / 192<br>(192 / 192) | 192 / 193<br>(192 / 192) |
| `mathri_asech_p0_x2` | (0, 1] | 112 / 23.5<br>(114 / 23.8) | 196 / 100<br>(197 / 100) | 196 / 100<br>(197 / 100) | 196 / 100<br>(196 / 100) |
| | All (log-uniform) | 115 / 26.9<br>(116 / 27.1) | 199 / 102<br>(200 / 102) | 199 / 102<br>(199 / 102) | 199 / 102<br>(200 / 102) |
| `mathri_asech_p0_x4` | (0, 1] | 146 / 21.6<br>(147 / 21.6) | 242 / 58.5<br>(242 / 58.4) | 242 / 58.5<br>(242 / 58.5) | 242 / 58.4<br>(242 / 58.5) |
| | All (log-uniform) | 155 / 24.2<br>(155 / 24.2) | 250 / 60.4<br>(250 / 60.3) | 250 / 60.4<br>(251 / 60.3) | 250 / 60.4<br>(251 / 60.2) |
| `mathri_asech_p0_x8` | (0, 1] | 195 / 19.8<br>(194 / 19.8) | 307 / 37.5<br>(307 / 37.5) | 307 / 37.6<br>(308 / 37.5) | 308 / 37.6<br>(308 / 37.4) |
| | All (log-uniform) | 219 / 22.8<br>(219 / 22.8) | 329 / 40.4<br>(329 / 40.4) | 330 / 40.4<br>(330 / 40.4) | 329 / 40.4<br>(329 / 40.2) |
| `mathri_asechf_p0` | (0, 1] | 126 / 32.0<br>(126 / 32.3) | 206 / 208<br>(209 / 209) | 206 / 208<br>(209 / 209) | 206 / 208<br>(209 / 209) |
| | All (log-uniform) | 108 / 30.9<br>(109 / 31.0) | 186 / 187<br>(184 / 186) | 186 / 187<br>(184 / 186) | 186 / 187<br>(184 / 186) |
| `mathri_asechf_p0_x4` | (0, 1] | 154 / 22.5<br>(156 / 22.7) | 233 / 58.8<br>(233 / 58.8) | 233 / 58.8<br>(233 / 58.9) | 233 / 58.7<br>(233 / 58.8) |
| | All (log-uniform) | 161 / 25.6<br>(161 / 25.8) | 242 / 61.4<br>(242 / 61.6) | 242 / 61.4<br>(242 / 61.5) | 242 / 61.5<br>(242 / 61.5) |
| `mathri_asechf_p0_x8` | (0, 1] | 209 / 19.6<br>(210 / 19.9) | 302 / 36.9<br>(299 / 36.6) | 301 / 36.9<br>(299 / 36.6) | 302 / 36.8<br>(299 / 36.6) |
| | All (log-uniform) | 214 / 20.4<br>(214 / 20.7) | 306 / 37.2<br>(305 / 37.3) | 305 / 37.3<br>(305 / 37.3) | 306 / 37.3<br>(305 / 37.2) |
| `mathri_asechf_p0_x16` | (0, 1] | 360 / 20.5<br>(357 / 20.4) | 468 / 28.6<br>(464 / 28.4) | 469 / 28.6<br>(465 / 28.4) | 469 / 28.6<br>(465 / 28.4) |
| | All (log-uniform) | 368 / 21.1<br>(365 / 21.1) | 478 / 29.3<br>(474 / 29.0) | 477 / 29.1<br>(474 / 28.9) | 478 / 29.2<br>(474 / 28.9) |

## `mathri_asech_p0`

`Mathri/Special/Asech/F64/P0/Fn.lean` computes `asech x = log((1 + √(1 - x²))/x)` on the FMA-free double-double logarithm
of `asinh_p0` (`log X + c`, rounded once). Below `2^-1000` it is `acsch_p0`'s first branch; else

    (A, B) = x < 1/2 ? (1, x) : (2(1 - x), 1 - x)     1 - x² = A - B², exactly
    s + sl ≈ √(A - B²)                                one Newton step from s = √(A - B²) rounded
    X  = (1 + s)/x                                    rounded
    c  = ((n - X·x) + (nl + sl))/n                    n + nl = 1 + s, exactly

The products in the two residuals are exact (Dekker), and `log X + c` is right to about `2^-95` (relative to
`2^-26`, the least result), so that only the last rounding counts.

## `mathri_asech_p3`

The binary64 program (`Mathri/Special/Asech/F64/Fn.lean`) is

    0 < x < 2^-1000:   asinh(1/(2^100·x)) + 100·log 2      (as acsch)
    2^-1000 ≤ x < 1:   asinh(√((1 - x)(1 + x))/x)

on the FMA-free `asinh_p0`. Near `1` the result is about `√(2(1 - x))`: the factor `1 - x` keeps its relative
accuracy, which `1/x` would lose. The argument is within `5·2^-53`, relative, and `asinh` keeps that
(`Mathri.Real.SubHom.err`).

## `mathri_asechf_p0`

`log((1 + √((1 - x)(1 + x)))/x)` in binary64 in the caller's mode, rounded to nearest on its words, within an ulp in every mode with no axiom ([`Gen.lean`](../Mathri/Special/Asech/F32/P0/Gen.lean)). One program, without FMA, serves every mode and every target.
