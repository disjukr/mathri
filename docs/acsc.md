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
| `mathri_acsc_p0` | ±[1, 1+π/2] | 142 / 42.5<br>(142 / 42.3) | 222 / 225<br>(222 / 223) | 223 / 224<br>(222 / 223) | 223 / 224<br>(222 / 224) |
| | All (log-uniform) | 22.1 / 5.3<br>(22.1 / 5.3) | 106 / 104<br>(106 / 106) | 106 / 103<br>(106 / 103) | 104 / 103<br>(106 / 104) |
| `mathri_acsc_p0_x2` | ±[1, 1+π/2] | 140 / 27.1<br>(140 / 27.2) | 221 / 112<br>(221 / 112) | 221 / 112<br>(221 / 112) | 221 / 112<br>(221 / 112) |
| | All (log-uniform) | 29.8 / 4.5<br>(29.8 / 4.5) | 112 / 56.2<br>(113 / 56.6) | 113 / 56.6<br>(112 / 56.3) | 112 / 56.4<br>(113 / 56.6) |
| `mathri_acsc_p0_x4` | ±[1, 1+π/2] | 168 / 21.9<br>(167 / 21.9) | 265 / 63.5<br>(265 / 63.9) | 266 / 64.0<br>(265 / 64.0) | 265 / 64.0<br>(266 / 64.0) |
| | All (log-uniform) | 60.2 / 5.8<br>(60.2 / 5.8) | 151 / 34.1<br>(152 / 34.4) | 151 / 34.4<br>(151 / 34.4) | 151 / 34.4<br>(152 / 34.3) |
| `mathri_acsc_p0_x8` | ±[1, 1+π/2] | 189 / 17.5<br>(188 / 17.5) | 290 / 35.1<br>(291 / 35.3) | 290 / 35.5<br>(290 / 35.4) | 290 / 35.4<br>(290 / 35.4) |
| | All (log-uniform) | 81.3 / 6.0<br>(81.5 / 6.0) | 178 / 21.1<br>(178 / 21.1) | 178 / 21.2<br>(177 / 21.2) | 178 / 21.1<br>(177 / 21.2) |
| `mathri_acscf_p0` | ±[1, 1+π/2] | 149 / 29.9<br>(149 / 29.1) | 229 / 229<br>(228 / 229) | 229 / 230<br>(228 / 229) | 229 / 229<br>(228 / 229) |
| | All (log-uniform) | 54.2 / 16.1<br>(52.9 / 15.3) | 130 / 132<br>(131 / 132) | 130 / 132<br>(131 / 132) | 130 / 132<br>(131 / 132) |
| `mathri_acscf_p0_x4` | ±[1, 1+π/2] | 180 / 27.1<br>(180 / 27.2) | 258 / 66.7<br>(258 / 66.8) | 258 / 66.6<br>(258 / 67.0) | 258 / 66.9<br>(258 / 66.9) |
| | All (log-uniform) | 128 / 19.1<br>(128 / 19.1) | 206 / 53.5<br>(206 / 53.4) | 206 / 53.5<br>(205 / 53.5) | 206 / 53.6<br>(206 / 53.4) |
| `mathri_acscf_p0_x8` | ±[1, 1+π/2] | 250 / 27.3<br>(250 / 27.2) | 347 / 42.2<br>(348 / 42.3) | 347 / 42.4<br>(348 / 42.2) | 348 / 42.4<br>(348 / 42.3) |
| | All (log-uniform) | 207 / 21.6<br>(207 / 21.6) | 304 / 36.7<br>(304 / 36.5) | 304 / 36.7<br>(303 / 36.5) | 305 / 36.6<br>(303 / 36.5) |
| `mathri_acscf_p0_x16` | ±[1, 1+π/2] | 421 / 25.0<br>(422 / 25.1) | 521 / 32.0<br>(524 / 32.1) | 522 / 32.0<br>(524 / 32.1) | 520 / 32.0<br>(523 / 32.1) |
| | All (log-uniform) | 418 / 24.8<br>(418 / 24.9) | 523 / 31.8<br>(524 / 32.0) | 523 / 32.0<br>(524 / 32.0) | 523 / 31.9<br>(524 / 32.1) |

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
