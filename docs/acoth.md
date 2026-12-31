# `mathri_acothf_*` and `mathri_acoth_*`

`acoth(x) = atanh(1/x)` for `|x| > 1`: `±1` give `±∞` (division by zero), `±∞` give `±0`, `|x| < 1` and NaN
give NaN (invalid, but for a NaN).

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_acothf_p0` | within 1 ulp | `Mathri.Special.Acoth.F32.P0.Gen.certified` |
| `mathri_acoth_p0` | within 1 ulp | `Mathri.Special.Acoth.F64.P0.Gen.certified` |
| `mathri_acoth_p2` (work version) | within 4 ulp | `Mathri.Special.Acoth.F64.P2.Gen.certified` |

No axiom, no FMA: one program serves both ladders.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_acoth_p0` | ±(1, 1+π/2] | 110 / 29.8<br>(110 / 29.7) | 191 / 193<br>(191 / 193) | 191 / 193<br>(191 / 193) | 191 / 193<br>(191 / 193) |
| | All (log-uniform) | 22.2 / 5.2<br>(22.2 / 5.2) | 106 / 106<br>(106 / 106) | 106 / 106<br>(106 / 105) | 106 / 106<br>(106 / 106) |
| `mathri_acoth_p0_x2` | ±(1, 1+π/2] | 99.6 / 18.5<br>(99.6 / 18.5) | 183 / 93.4<br>(183 / 93.3) | 183 / 93.4<br>(183 / 93.3) | 183 / 93.4<br>(183 / 93.3) |
| | All (log-uniform) | 27.1 / 4.3<br>(27.1 / 4.3) | 111 / 55.5<br>(111 / 55.5) | 111 / 55.3<br>(111 / 55.5) | 110 / 55.0<br>(111 / 55.5) |
| `mathri_acoth_p0_x4` | ±(1, 1+π/2] | 131 / 17.2<br>(131 / 17.2) | 220 / 53.7<br>(220 / 53.5) | 220 / 53.6<br>(220 / 53.6) | 220 / 53.4<br>(220 / 53.5) |
| | All (log-uniform) | 57.9 / 5.6<br>(57.9 / 5.6) | 148 / 33.9<br>(148 / 33.9) | 148 / 33.9<br>(148 / 33.8) | 148 / 33.9<br>(148 / 33.9) |
| `mathri_acoth_p0_x8` | ±(1, 1+π/2] | 169 / 15.7<br>(168 / 15.6) | 266 / 32.3<br>(266 / 32.4) | 266 / 32.4<br>(265 / 32.4) | 266 / 32.4<br>(266 / 32.4) |
| | All (log-uniform) | 77.6 / 5.9<br>(78.0 / 5.9) | 176 / 21.0<br>(176 / 21.1) | 177 / 21.0<br>(176 / 21.1) | 177 / 20.9<br>(176 / 20.9) |
| `mathri_acothf_p0` | ±(1, 1+π/2] | 129 / 37.3<br>(127 / 37.3) | 210 / 213<br>(211 / 216) | 210 / 213<br>(211 / 216) | 210 / 213<br>(211 / 216) |
| | All (log-uniform) | 78.5 / 27.9<br>(79.2 / 27.8) | 155 / 159<br>(155 / 158) | 155 / 159<br>(155 / 157) | 155 / 159<br>(155 / 157) |
| `mathri_acothf_p0_x4` | ±(1, 1+π/2] | 139 / 22.1<br>(139 / 22.2) | 217 / 55.5<br>(216 / 55.5) | 218 / 55.7<br>(216 / 55.6) | 217 / 55.7<br>(216 / 55.7) |
| | All (log-uniform) | 135 / 22.9<br>(135 / 22.9) | 215 / 54.6<br>(214 / 54.7) | 215 / 54.7<br>(215 / 54.7) | 215 / 54.6<br>(215 / 54.7) |
| `mathri_acothf_p0_x8` | ±(1, 1+π/2] | 209 / 20.6<br>(212 / 20.6) | 303 / 36.6<br>(311 / 38.1) | 303 / 36.6<br>(311 / 38.1) | 303 / 36.6<br>(311 / 38.2) |
| | All (log-uniform) | 224 / 22.5<br>(226 / 22.2) | 317 / 38.2<br>(326 / 40.1) | 316 / 38.2<br>(325 / 40.1) | 317 / 38.2<br>(325 / 40.2) |
| `mathri_acothf_p0_x16` | ±(1, 1+π/2] | 377 / 21.8<br>(377 / 21.7) | 489 / 29.9<br>(490 / 29.9) | 489 / 29.8<br>(489 / 30.0) | 488 / 29.9<br>(490 / 29.9) |
| | All (log-uniform) | 400 / 22.9<br>(399 / 22.9) | 509 / 31.1<br>(509 / 31.2) | 509 / 31.1<br>(508 / 31.1) | 509 / 31.1<br>(509 / 31.1) |

## `mathri_acoth_p0`

`Mathri/Special/Acoth/F64/P0/Fn.lean`, with `a = |x|`, on the FMA-free double-double logarithm of `atanh_p0` (`log X + c`,
rounded once):

    1 < a < 3·2^25:   (log X + (T/X + e))/2     d = a - 1 (exact), q = 2/d rounded, X + T = 1 + q (exact)
    3·2^25 ≤ a:       1/a

The rounding of `q` alone would cost an ulp. Its residual `2 - q·d` is exact (Dekker's product), and
`e = (2 - q·d)/(d + 2)` is the first-order term of `log(1 + 2/d) - log(1 + q)`, right to about `2^-101`
(`Mathri.Real.log1p_recip`), so that only the last rounding counts.

## `mathri_acoth_p2`

With `a = |x|`, the binary64 program (`Mathri/Special/Acoth/F64/Fn.lean`) is

    1 < a < 2^53:   log1p(2/(a - 1))/2
    2^53 ≤ a:       1/a

on the FMA-free `log1p_p0`. `a - 1` is exact below `2^53`, so near `1`, where `1/a` would lose the accuracy
of `a - 1`, only the quotient is rounded. A relative error of the argument of `log(1 + ·)` is no larger in the
result (`Mathri.Real.SubHom.err`: the function is concave and `0` at `0`), so the quotient costs one ulp
and `log1p_p0` two at most (`Mathri.F64.near_ulp`). From `2^53` up `acoth a = 1/a` to `2^-53`, relative.

## `mathri_acothf_p0`

`log((x + 1)/(x - 1))/2` for `1 < |x| < 2^14` and `1/x` above, in binary64 in the caller's mode, rounded to nearest on its words, within an ulp in every mode with no axiom ([`Gen.lean`](../Mathri/Special/Acoth/F32/P0/Gen.lean)). One program, without FMA, serves every mode and every target.
