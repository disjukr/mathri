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
| `mathri_asech_p0` | (0, 1] | 118 / 43.1<br>(120 / 43.1) | 205 / 206<br>(203 / 206) | 205 / 206<br>(204 / 206) | 205 / 206<br>(205 / 206) |
| | All (log-uniform) | 108 / 39.1<br>(108 / 39.1) | 193 / 195<br>(194 / 195) | 193 / 195<br>(193 / 195) | 193 / 195<br>(193 / 195) |
| `mathri_asech_p0_x2` | (0, 1] | 112 / 23.6<br>(112 / 23.6) | 197 / 102<br>(197 / 101) | 197 / 101<br>(197 / 101) | 197 / 102<br>(197 / 101) |
| | All (log-uniform) | 115 / 26.9<br>(114 / 27.0) | 200 / 102<br>(200 / 102) | 200 / 102<br>(200 / 102) | 200 / 102<br>(200 / 102) |
| `mathri_asech_p0_x4` | (0, 1] | 145 / 21.7<br>(145 / 21.8) | 233 / 57.0<br>(234 / 57.2) | 232 / 57.0<br>(235 / 57.1) | 233 / 57.1<br>(234 / 57.1) |
| | All (log-uniform) | 154 / 24.4<br>(154 / 24.4) | 244 / 59.3<br>(244 / 59.3) | 244 / 59.3<br>(244 / 59.4) | 244 / 59.2<br>(244 / 59.3) |
| `mathri_asech_p0_x8` | (0, 1] | 194 / 20.9<br>(194 / 20.7) | 314 / 37.9<br>(314 / 37.9) | 314 / 38.0<br>(312 / 37.8) | 314 / 38.0<br>(314 / 37.8) |
| | All (log-uniform) | 219 / 23.9<br>(219 / 23.8) | 334 / 40.5<br>(334 / 40.4) | 334 / 40.5<br>(334 / 40.5) | 334 / 40.5<br>(334 / 40.5) |
| `mathri_asechf_p0` | (0, 1] | 129 / 32.9<br>(128 / 32.7) | 207 / 208<br>(207 / 208) | 207 / 208<br>(207 / 208) | 207 / 208<br>(207 / 208) |
| | All (log-uniform) | 109 / 31.4<br>(109 / 31.3) | 186 / 188<br>(186 / 188) | 186 / 188<br>(186 / 188) | 186 / 188<br>(186 / 188) |
| `mathri_asechf_p0_x4` | (0, 1] | 157 / 22.9<br>(156 / 22.9) | 232 / 58.7<br>(229 / 57.8) | 231 / 58.7<br>(231 / 58.1) | 232 / 58.7<br>(230 / 58.5) |
| | All (log-uniform) | 163 / 26.5<br>(162 / 26.4) | 243 / 61.8<br>(243 / 62.0) | 243 / 61.9<br>(243 / 61.9) | 243 / 61.9<br>(243 / 61.8) |
| `mathri_asechf_p0_x8` | (0, 1] | 207 / 20.0<br>(206 / 20.3) | 299 / 35.8<br>(299 / 35.9) | 299 / 35.9<br>(299 / 35.9) | 299 / 35.8<br>(299 / 35.9) |
| | All (log-uniform) | 212 / 21.4<br>(212 / 21.4) | 305 / 36.4<br>(305 / 36.5) | 305 / 36.5<br>(304 / 36.4) | 305 / 36.5<br>(304 / 36.4) |
| `mathri_asechf_p0_x16` | (0, 1] | 369 / 22.1<br>(371 / 22.1) | 485 / 29.7<br>(486 / 29.6) | 484 / 29.6<br>(486 / 29.5) | 485 / 29.6<br>(486 / 29.5) |
| | All (log-uniform) | 377 / 22.8<br>(379 / 22.9) | 494 / 30.2<br>(493 / 30.0) | 495 / 30.3<br>(495 / 30.2) | 494 / 30.2<br>(495 / 30.2) |

## `mathri_asech_p0`

`Mathri/Special/Asech/F64/P0/Fn.lean` computes `asech x = log((1 + √(1 - x²))/x)` on the FMA-free double-double logarithm
of `asinh_p0` (`log X + c`, rounded once). Below `2^-1000` it is `acsch_p0`'s first branch; else

    (A, B) = x < 1/2 ? (1, x) : (2(1 - x), 1 - x)     1 - x² = A - B², exactly
    s + sl ≈ √(A - B²)                                one Newton step from s = √(A - B²) rounded
    X  = (1 + s)/x                                    rounded
    c  = ((n - X·x) + (nl + sl))/n                    n + nl = 1 + s, exactly

The products in the two residuals are exact (Dekker), and `log X + c` is right to about `2^-95` (relative to
`2^-26`, the least result), so that only the last rounding counts.

## `mathri_asech_p3` and `mathri_asechf_p0`

The binary64 program (`Mathri/Special/Asech/F64/Fn.lean`) is

    0 < x < 2^-1000:   asinh(1/(2^100·x)) + 100·log 2      (as acsch)
    2^-1000 ≤ x < 1:   asinh(√((1 - x)(1 + x))/x)

on the FMA-free `asinh_p0`. Near `1` the result is about `√(2(1 - x))`: the factor `1 - x` keeps its relative
accuracy, which `1/x` would lose. The argument is within `5·2^-53`, relative, and `asinh` keeps that
(`Mathri.Real.SubHom.err`).

The binary32 program (`Mathri.IR.via64`) runs it on the binary32 argument and rounds once.
