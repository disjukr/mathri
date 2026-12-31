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
| `mathri_acsc_p0` | ±[1, 1+π/2] | 140 / 42.2<br>(140 / 42.4) | 221 / 224<br>(223 / 224) | 221 / 224<br>(223 / 224) | 221 / 224<br>(223 / 224) |
| | All (log-uniform) | 22.2 / 5.3<br>(22.2 / 5.3) | 105 / 105<br>(106 / 106) | 105 / 105<br>(106 / 106) | 105 / 105<br>(106 / 106) |
| `mathri_acsc_p0_x2` | ±[1, 1+π/2] | 140 / 26.9<br>(140 / 26.9) | 221 / 113<br>(221 / 113) | 221 / 113<br>(221 / 113) | 221 / 113<br>(221 / 113) |
| | All (log-uniform) | 29.8 / 4.5<br>(29.8 / 4.5) | 113 / 56.7<br>(113 / 56.7) | 113 / 56.7<br>(113 / 56.7) | 112 / 56.3<br>(113 / 56.6) |
| `mathri_acsc_p0_x4` | ±[1, 1+π/2] | 167 / 21.7<br>(167 / 21.6) | 260 / 63.0<br>(260 / 62.9) | 260 / 62.9<br>(262 / 63.5) | 260 / 62.9<br>(262 / 63.3) |
| | All (log-uniform) | 61.6 / 6.0<br>(61.5 / 6.0) | 151 / 34.5<br>(151 / 34.2) | 151 / 34.3<br>(151 / 34.4) | 151 / 34.4<br>(151 / 34.3) |
| `mathri_acsc_p0_x8` | ±[1, 1+π/2] | 193 / 17.1<br>(193 / 17.1) | 287 / 35.0<br>(288 / 35.2) | 287 / 34.8<br>(289 / 35.2) | 287 / 34.9<br>(289 / 35.2) |
| | All (log-uniform) | 80.1 / 5.9<br>(80.1 / 5.9) | 172 / 20.6<br>(173 / 20.6) | 172 / 20.6<br>(173 / 20.6) | 173 / 20.6<br>(173 / 20.6) |
| `mathri_acscf_p0` | ±[1, 1+π/2] | 149 / 29.6<br>(148 / 29.2) | 228 / 229<br>(228 / 229) | 228 / 229<br>(228 / 229) | 228 / 229<br>(228 / 229) |
| | All (log-uniform) | 54.4 / 15.9<br>(54.4 / 15.7) | 130 / 131<br>(130 / 131) | 130 / 131<br>(130 / 131) | 130 / 132<br>(130 / 132) |
| `mathri_acscf_p0_x4` | ±[1, 1+π/2] | 187 / 26.4<br>(187 / 26.3) | 268 / 68.8<br>(267 / 68.7) | 268 / 68.7<br>(267 / 68.7) | 268 / 68.9<br>(267 / 68.5) |
| | All (log-uniform) | 126 / 18.8<br>(126 / 19.0) | 203 / 51.9<br>(202 / 51.8) | 203 / 51.6<br>(202 / 51.7) | 203 / 51.8<br>(202 / 51.7) |
| `mathri_acscf_p0_x8` | ±[1, 1+π/2] | 257 / 23.3<br>(255 / 23.2) | 351 / 42.4<br>(350 / 42.4) | 349 / 42.3<br>(350 / 42.5) | 349 / 42.5<br>(349 / 42.4) |
| | All (log-uniform) | 217 / 19.9<br>(215 / 19.9) | 312 / 37.6<br>(312 / 37.7) | 312 / 37.7<br>(312 / 37.7) | 313 / 37.7<br>(313 / 37.7) |
| `mathri_acscf_p0_x16` | ±[1, 1+π/2] | 350 / 20.7<br>(351 / 20.6) | 464 / 28.5<br>(461 / 28.3) | 464 / 28.5<br>(461 / 28.3) | 465 / 28.5<br>(461 / 28.4) |
| | All (log-uniform) | 341 / 19.9<br>(342 / 19.9) | 451 / 27.8<br>(448 / 27.7) | 451 / 27.8<br>(450 / 27.7) | 451 / 27.8<br>(450 / 27.7) |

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

## `mathri_acsc_p3`

With `a = |x|`, the binary64 program (`Mathri/Special/Acsc/F64/Fn.lean`) is

    1 ≤ a < 2^27:   atan2(1, √((a - 1)(a + 1)))
    2^27 ≤ a:       1/a

on the FMA-free `atan2_p0`. Near `1` the result is about `π/2 - √(2(a - 1))`, and the factor `a - 1` keeps its
relative accuracy, which `1/a` would lose. The root is within `4·2^-53`, relative (`rad_near`), and `arctan`,
concave on `[0, ∞)` and `0` at `0`, makes that no larger (`Mathri.Real.SubHom.err`).

## `mathri_acscf_p0`

`atan(1/√((|x| - 1)(|x| + 1)))`, with the sign of `x`, in binary64 in the caller's mode, rounded to nearest on its words (`±1` and `1/x` from `2^14` up apart), within an ulp in every mode with no axiom ([`Gen.lean`](../Mathri/Special/Acsc/F32/P0/Gen.lean)). One program, without FMA, serves every mode and every target.
