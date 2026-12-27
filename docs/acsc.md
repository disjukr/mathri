# `mathri_acscf_*` and `mathri_acsc_*`

`acsc(x) = asin(1/x)` for `|x| ≥ 1`: `±∞` give `±0`, `|x| < 1` and NaN give NaN (invalid, but for a NaN).

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_acscf_p0` | within 1 ulp | `Mathri.Special.Acsc.F32.P0.Gen.certified` |
| `mathri_acsc_p0` | within 1 ulp | `Mathri.Special.Acsc.F64.P0.Gen.certified` |
| `mathri_acsc_p3` (work version) | within 8 ulp | `Mathri.Special.Acsc.F64.P3.Gen.certified` |

No axiom, no FMA: one program serves both ladders.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_acsc_p0` | ±[1, 1+π/2] | 141 / 42.3<br>(141 / 42.3) | 224 / 225<br>(225 / 226) | 225 / 224<br>(225 / 226) | 224 / 224<br>(224 / 226) |
| | All (log-uniform) | 22.1 / 5.3<br>(22.2 / 5.3) | 106 / 106<br>(105 / 105) | 106 / 106<br>(105 / 105) | 106 / 106<br>(105 / 105) |
| `mathri_acsc_p0_x2` | ±[1, 1+π/2] | 140 / 27.1<br>(140 / 27.1) | 221 / 112<br>(221 / 112) | 221 / 112<br>(221 / 112) | 221 / 112<br>(221 / 112) |
| | All (log-uniform) | 29.8 / 4.5<br>(29.8 / 4.5) | 112 / 56.6<br>(112 / 56.2) | 113 / 56.3<br>(112 / 56.2) | 113 / 56.6<br>(113 / 56.3) |
| `mathri_acsc_p0_x4` | ±[1, 1+π/2] | 168 / 21.8<br>(167 / 21.9) | 265 / 63.4<br>(266 / 63.6) | 265 / 63.8<br>(265 / 63.7) | 265 / 63.5<br>(265 / 63.6) |
| | All (log-uniform) | 60.4 / 5.8<br>(60.3 / 5.8) | 151 / 34.1<br>(152 / 34.1) | 151 / 34.2<br>(151 / 34.1) | 151 / 34.1<br>(151 / 34.1) |
| `mathri_acsc_p0_x8` | ±[1, 1+π/2] | 189 / 17.6<br>(189 / 17.6) | 291 / 35.2<br>(289 / 35.2) | 290 / 35.4<br>(290 / 35.3) | 291 / 35.3<br>(289 / 35.3) |
| | All (log-uniform) | 81.3 / 6.1<br>(81.6 / 6.1) | 178 / 21.1<br>(178 / 21.1) | 178 / 21.1<br>(178 / 21.2) | 178 / 21.1<br>(178 / 21.1) |
| `mathri_acscf_p0` | ±[1, 1+π/2] | 149 / 29.5<br>(148 / 29.8) | 229 / 229<br>(229 / 230) | 229 / 229<br>(229 / 230) | 229 / 229<br>(228 / 229) |
| | All (log-uniform) | 54.2 / 16.0<br>(53.2 / 15.4) | 130 / 132<br>(131 / 132) | 130 / 132<br>(131 / 132) | 130 / 132<br>(131 / 132) |
| `mathri_acscf_p0_x4` | ±[1, 1+π/2] | 180 / 27.0<br>(180 / 27.2) | 258 / 66.9<br>(258 / 66.9) | 258 / 66.7<br>(258 / 66.5) | 258 / 66.8<br>(258 / 66.7) |
| | All (log-uniform) | 128 / 19.0<br>(128 / 19.0) | 205 / 53.3<br>(206 / 53.3) | 205 / 53.2<br>(206 / 53.3) | 205 / 53.2<br>(206 / 53.4) |
| `mathri_acscf_p0_x8` | ±[1, 1+π/2] | 251 / 27.1<br>(248 / 26.9) | 347 / 42.1<br>(348 / 42.2) | 347 / 42.1<br>(348 / 42.3) | 347 / 42.2<br>(348 / 42.3) |
| | All (log-uniform) | 209 / 21.7<br>(207 / 21.5) | 304 / 36.8<br>(303 / 36.4) | 304 / 36.7<br>(303 / 36.4) | 303 / 36.8<br>(303 / 36.4) |
| `mathri_acscf_p0_x16` | ±[1, 1+π/2] | 421 / 25.1<br>(422 / 25.1) | 523 / 32.1<br>(524 / 32.1) | 525 / 32.2<br>(524 / 32.2) | 524 / 32.2<br>(524 / 32.2) |
| | All (log-uniform) | 418 / 25.0<br>(417 / 24.6) | 520 / 31.9<br>(525 / 32.0) | 521 / 32.0<br>(524 / 32.1) | 520 / 31.9<br>(524 / 31.9) |

## `mathri_acsc_p0`

`Mathri/Special/Acsc/F64/P0/Fn.lean`, with `a = |x|`: `acsc a = arctan(1/S) = π/2 - arctan S`, `S = √(a² - 1)`, on the
double-double `atan` core of `atan_p0`, below `2^27`; from there up `1/a`. The core's argument, `S` below `1` and
`1/S` from `1` up, is a double-double right to about `2^-90`:

    e  = a - 1 (exact below 2)
    (U, V) = a < 2 ? (2e, e²) : (a², -1)      a² - 1 = U + V + pl, pl the error of the square (Dekker)
    s + sl ≈ S = √(a² - 1)                    one Newton step from s = √(U + V) rounded
    qh + ql ≈ 1/S                             where s ≥ 1

(`Mathri/Special/Acsc/F64/P0/Red.lean`), and the core is within `2^-55`, relative, of `arctan S` or `arctan(1/S)`.
Only the last rounding counts.

## `mathri_acsc_p3` and `mathri_acscf_p0`

With `a = |x|`, the binary64 program (`Mathri/Special/Acsc/F64/Fn.lean`) is

    1 ≤ a < 2^27:   atan2(1, √((a - 1)(a + 1)))
    2^27 ≤ a:       1/a

on the FMA-free `atan2_p0`. Near `1` the result is about `π/2 - √(2(a - 1))`, and the factor `a - 1` keeps its
relative accuracy, which `1/a` would lose. The root is within `4·2^-53`, relative (`rad_near`), and `arctan`,
concave on `[0, ∞)` and `0` at `0`, makes that no larger (`Mathri.Real.SubHom.err`).

The binary32 program (`Mathri.IR.via64`) runs it on the binary32 argument and rounds once.
