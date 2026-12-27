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
| `mathri_acoth_p0` | ±(1, 1+π/2] | 109 / 29.4<br>(109 / 29.5) | 190 / 196<br>(190 / 196) | 190 / 196<br>(191 / 196) | 190 / 196<br>(190 / 196) |
| | All (log-uniform) | 22.3 / 5.3<br>(22.3 / 5.3) | 106 / 107<br>(106 / 104) | 103 / 105<br>(106 / 104) | 106 / 106<br>(106 / 105) |
| `mathri_acoth_p0_x2` | ±(1, 1+π/2] | 100 / 18.7<br>(100 / 18.5) | 182 / 93.6<br>(182 / 93.6) | 182 / 93.6<br>(183 / 93.6) | 182 / 93.7<br>(182 / 93.6) |
| | All (log-uniform) | 27.2 / 4.2<br>(27.2 / 4.2) | 110 / 55.5<br>(110 / 55.2) | 110 / 55.2<br>(110 / 55.0) | 111 / 55.5<br>(110 / 55.1) |
| `mathri_acoth_p0_x4` | ±(1, 1+π/2] | 131 / 17.4<br>(131 / 17.4) | 224 / 54.1<br>(224 / 54.0) | 224 / 54.2<br>(224 / 53.9) | 223 / 54.3<br>(224 / 53.6) |
| | All (log-uniform) | 58.2 / 5.7<br>(58.2 / 5.7) | 150 / 33.6<br>(149 / 33.7) | 149 / 33.6<br>(150 / 33.6) | 149 / 33.6<br>(149 / 33.5) |
| `mathri_acoth_p0_x8` | ±(1, 1+π/2] | 167 / 16.6<br>(166 / 16.4) | 268 / 32.3<br>(272 / 32.0) | 271 / 32.1<br>(273 / 32.2) | 267 / 32.3<br>(270 / 32.0) |
| | All (log-uniform) | 78.7 / 6.1<br>(78.8 / 6.0) | 182 / 21.0<br>(182 / 20.9) | 181 / 20.9<br>(181 / 21.0) | 182 / 21.0<br>(181 / 20.9) |
| `mathri_acothf_p0` | ±(1, 1+π/2] | 128 / 37.6<br>(129 / 37.7) | 207 / 212<br>(207 / 211) | 207 / 211<br>(207 / 210) | 207 / 209<br>(207 / 210) |
| | All (log-uniform) | 77.0 / 27.8<br>(77.1 / 27.8) | 154 / 158<br>(154 / 158) | 154 / 158<br>(154 / 158) | 154 / 158<br>(154 / 158) |
| `mathri_acothf_p0_x4` | ±(1, 1+π/2] | 139 / 22.2<br>(139 / 22.1) | 219 / 55.7<br>(220 / 55.1) | 219 / 55.8<br>(220 / 55.3) | 219 / 55.6<br>(219 / 55.3) |
| | All (log-uniform) | 136 / 23.0<br>(136 / 23.1) | 217 / 55.1<br>(216 / 54.4) | 217 / 55.1<br>(217 / 54.5) | 217 / 54.9<br>(217 / 54.1) |
| `mathri_acothf_p0_x8` | ±(1, 1+π/2] | 216 / 21.9<br>(212 / 20.6) | 311 / 37.9<br>(314 / 37.9) | 312 / 38.1<br>(313 / 38.2) | 311 / 38.0<br>(311 / 38.0) |
| | All (log-uniform) | 230 / 22.8<br>(230 / 22.8) | 324 / 39.9<br>(327 / 39.7) | 326 / 39.8<br>(326 / 39.8) | 325 / 39.8<br>(327 / 39.8) |
| `mathri_acothf_p0_x16` | ±(1, 1+π/2] | 387 / 23.3<br>(388 / 23.4) | 494 / 30.2<br>(502 / 30.8) | 496 / 30.4<br>(502 / 30.8) | 495 / 30.4<br>(501 / 30.8) |
| | All (log-uniform) | 404 / 24.2<br>(405 / 24.2) | 515 / 31.6<br>(521 / 32.0) | 517 / 31.8<br>(521 / 32.0) | 516 / 31.7<br>(521 / 32.0) |

## `mathri_acoth_p0`

`Mathri/Special/Acoth/F64/P0/Fn.lean`, with `a = |x|`, on the FMA-free double-double logarithm of `atanh_p0` (`log X + c`,
rounded once):

    1 < a < 3·2^25:   (log X + (T/X + e))/2     d = a - 1 (exact), q = 2/d rounded, X + T = 1 + q (exact)
    3·2^25 ≤ a:       1/a

The rounding of `q` alone would cost an ulp. Its residual `2 - q·d` is exact (Dekker's product), and
`e = (2 - q·d)/(d + 2)` is the first-order term of `log(1 + 2/d) - log(1 + q)`, right to about `2^-101`
(`Mathri.Real.log1p_recip`), so that only the last rounding counts.

## `mathri_acoth_p2` and `mathri_acothf_p0`

With `a = |x|`, the binary64 program (`Mathri/Special/Acoth/F64/Fn.lean`) is

    1 < a < 2^53:   log1p(2/(a - 1))/2
    2^53 ≤ a:       1/a

on the FMA-free `log1p_p0`. `a - 1` is exact below `2^53`, so near `1`, where `1/a` would lose the accuracy
of `a - 1`, only the quotient is rounded. A relative error of the argument of `log(1 + ·)` is no larger in the
result (`Mathri.Real.SubHom.err`: the function is concave and `0` at `0`), so the quotient costs one ulp
and `log1p_p0` two at most (`Mathri.F64.near_ulp`). From `2^53` up `acoth a = 1/a` to `2^-53`, relative.

The binary32 program (`Mathri.IR.via64`) runs it on the binary32 argument and rounds once.
