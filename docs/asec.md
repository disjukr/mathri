# `mathri_asecf_*` and `mathri_asec_*`

`asec(x) = acos(1/x)` for `|x| ≥ 1`, with values in `[0, π]`: `1` gives `+0`, `±∞` give `RN(π/2)`, `|x| < 1` and
NaN give NaN (invalid, but for a NaN).

| Program | Accuracy | Theorem |
|---|---|---|
| `mathri_asecf_cr` | correctly rounded | `Mathri.Special.Asec.F32.CR.Gen.certified` |
| `mathri_asecf_in` | strict enclosure | `Mathri.Special.Asec.F32.IN.Gen.certified` |
| `mathri_asecf_p0` (not registered: `_p0` runs `_cr`) | within 1 ulp | `Mathri.Special.Asec.F32.P0.Gen.certified` |
| `mathri_asec_p0` | within 1 ulp | `Mathri.Special.Asec.F64.P0.Gen.certified` |
| `mathri_asec_p3` (work version) | within 8 ulp | `Mathri.Special.Asec.F64.P3.Gen.certified` |

`_cr` and `_in` rest on the axiom `Mathri.TMD.asecf_cell`, the others on none. No FMA: one program serves both
ladders.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_asec_p0` | ±[1, 1+π/2] | 142 / 50.0<br>(142 / 50.1) | 222 / 222<br>(222 / 222) | 222 / 222<br>(222 / 222) | 222 / 222<br>(222 / 222) |
| | All (log-uniform) | 7.5 / 6.9<br>(7.5 / 6.9) | 98.8 / 99.1<br>(96.1 / 96.2) | 98.8 / 98.9<br>(96.0 / 96.7) | 98.8 / 99.0<br>(96.4 / 96.3) |
| `mathri_asec_p0_x2` | ±[1, 1+π/2] | 140 / 31.8<br>(140 / 31.8) | 221 / 112<br>(221 / 112) | 221 / 113<br>(221 / 112) | 221 / 113<br>(221 / 112) |
| | All (log-uniform) | 27.4 / 6.2<br>(27.4 / 6.2) | 109 / 54.7<br>(109 / 54.5) | 110 / 54.7<br>(109 / 54.7) | 110 / 54.8<br>(109 / 54.6) |
| `mathri_asec_p0_x4` | ±[1, 1+π/2] | 170 / 26.2<br>(170 / 26.2) | 260 / 63.2<br>(260 / 63.1) | 260 / 63.1<br>(261 / 63.1) | 260 / 63.2<br>(260 / 63.1) |
| | All (log-uniform) | 66.2 / 8.3<br>(66.1 / 8.4) | 159 / 36.3<br>(158 / 36.2) | 158 / 36.3<br>(159 / 36.2) | 158 / 36.2<br>(158 / 36.4) |
| `mathri_asec_p0_x8` | ±[1, 1+π/2] | 206 / 21.9<br>(206 / 21.9) | 304 / 37.0<br>(303 / 37.0) | 303 / 36.9<br>(303 / 36.9) | 304 / 37.0<br>(303 / 36.8) |
| | All (log-uniform) | 107 / 9.8<br>(107 / 9.8) | 201 / 24.3<br>(201 / 24.2) | 200 / 24.2<br>(201 / 24.3) | 200 / 24.3<br>(200 / 24.2) |
| `mathri_asecf_cr` | ±[1, 1+π/2] | 148 / 53.3<br>(148 / 53.4) | 258 / 260<br>(258 / 260) | 259 / 261<br>(259 / 261) | 259 / 265<br>(259 / 265) |
| | All (log-uniform) | 48.7 / 31.0<br>(48.6 / 31.2) | 173 / 174<br>(173 / 174) | 175 / 175<br>(175 / 176) | 175 / 179<br>(175 / 180) |
| `mathri_asecf_cr_x4` | ±[1, 1+π/2] | 163 / 28.0<br>(163 / 28.0) | 268 / 68.3<br>(268 / 68.3) | 268 / 68.4<br>(268 / 68.3) | 269 / 68.5<br>(269 / 68.4) |
| | All (log-uniform) | 129 / 24.1<br>(129 / 24.1) | 233 / 59.7<br>(234 / 59.8) | 234 / 59.8<br>(234 / 59.7) | 235 / 59.9<br>(235 / 59.8) |
| `mathri_asecf_cr_x8` | ±[1, 1+π/2] | 234 / 24.0<br>(234 / 23.8) | 354 / 42.7<br>(353 / 42.6) | 354 / 42.6<br>(353 / 42.6) | 366 / 44.1<br>(365 / 44.0) |
| | All (log-uniform) | 217 / 21.4<br>(217 / 21.1) | 335 / 40.4<br>(335 / 40.2) | 336 / 40.4<br>(335 / 40.3) | 346 / 42.0<br>(345 / 42.0) |
| `mathri_asecf_cr_x16` | ±[1, 1+π/2] | 412 / 24.0<br>(415 / 24.1) | 549 / 33.4<br>(548 / 33.5) | 545 / 33.5<br>(546 / 33.6) | 559 / 34.2<br>(559 / 34.3) |
| | All (log-uniform) | 394 / 22.8<br>(397 / 22.9) | 532 / 32.4<br>(530 / 32.4) | 528 / 32.5<br>(528 / 32.4) | 542 / 33.2<br>(540 / 33.1) |

## `mathri_asec_p0`

`Mathri/Special/Asec/F64/P0/Fn.lean`, with `a = |x|`: `asec a = arctan S = π/2 - arctan(1/S)`, `S = √(a² - 1)`, and
`asec(-a) = π - asec a`, on the double-double `atan` core of `atan_p0`, below `2^54`; from there up `RN(π/2)`. The
core's argument, `S` below `1` and `1/S` from `1` up, is that of `acsc_p0` ([acsc.md](acsc.md)), a
double-double right to about `2^-90`:

    e  = a - 1 (exact below 2)
    (U, V) = a < 2 ? (2e, e²) : (a², -1)      a² - 1 = U + V + pl, pl the error of the square (Dekker)
    s + sl ≈ S = √(a² - 1)                    one Newton step from s = √(U + V) rounded
    qh + ql ≈ 1/S                             where s ≥ 1

(`Mathri/Special/Acsc/F64/P0/Red.lean`), and the core is within `2^-55`, relative, of `arctan S` or `arctan(1/S)`.
Only the last rounding counts.

## `mathri_asecf_cr` and `mathri_asecf_in`

Both run `asec_p0` on the binary32 argument (`Mathri/Special/Asec/F32/Fn.lean`), or take the binary64 listed for one of the
23 exceptions (a perfect hash of the word), and round it once, or return its two binary32 neighbours. The
binary64 lies in the cell of `asec x` on the grid of the binary32 values and their midpoints (`asec_cell`), so
it rounds like `asec x`:

- for `1 < |x| < 2^26`, both signs, by the axiom `Mathri.TMD.asecf_cell`: `tools/tmd_asecf_cell.c` evaluates
  `asec x` with MPFR for all 436,207,614 inputs and lists those with a point of the grid within `2^-50·asec x`
  (501 s on 4 threads of a cloud machine), while `asec_p0` is within `2^-51·asec x`;
- at `-1`, in the cell of `π`, and from `2^26` up, where `|asec x - π/2| < 1.5·10^-8`, in that of `π/2`: proved.

## `mathri_asec_p3` and `mathri_asecf_p0`

With `a = |x|`, the binary64 program (`Mathri/Special/Asec/F64/Fn.lean`) is

    1 ≤ a < 2^100:   atan2(√((a - 1)(a + 1)), ±1)
    2^100 ≤ a:       atan2(a, ±1)

with the sign of `x` on the `1`, on the FMA-free `atan2_p0`: `atan2(s, -1) = π - arctan s`. Near `1` the result
is about `√(2(a - 1))`: the factor `a - 1` keeps its relative accuracy, which `1/a` would lose. The root is
within `4·2^-53`, relative (`rad_near`), and `arctan` keeps that (`Mathri.Real.SubHom.err`).

The binary32 program (`Mathri.IR.via64`) runs it on the binary32 argument and rounds once.
