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
| `mathri_asec_p0` | ±[1, 1+π/2] | 142 / 50.0<br>(142 / 50.2) | 222 / 224<br>(222 / 224) | 223 / 224<br>(222 / 223) | 222 / 224<br>(222 / 224) |
| | All (log-uniform) | 7.5 / 6.9<br>(7.5 / 7.0) | 95.8 / 95.8<br>(97.3 / 95.9) | 98.9 / 98.5<br>(95.9 / 96.2) | 96.7 / 99.2<br>(96.0 / 95.9) |
| `mathri_asec_p0_x2` | ±[1, 1+π/2] | 140 / 31.8<br>(140 / 31.7) | 222 / 112<br>(222 / 112) | 222 / 112<br>(222 / 112) | 222 / 112<br>(222 / 112) |
| | All (log-uniform) | 27.4 / 6.2<br>(27.4 / 6.2) | 109 / 54.5<br>(109 / 54.6) | 109 / 54.4<br>(109 / 54.4) | 109 / 54.4<br>(109 / 54.5) |
| `mathri_asec_p0_x4` | ±[1, 1+π/2] | 170 / 26.5<br>(170 / 26.5) | 263 / 63.3<br>(263 / 63.5) | 263 / 63.5<br>(263 / 63.4) | 263 / 63.4<br>(263 / 63.5) |
| | All (log-uniform) | 65.6 / 8.3<br>(65.9 / 8.3) | 155 / 35.2<br>(155 / 35.6) | 156 / 35.7<br>(155 / 35.6) | 156 / 35.7<br>(155 / 35.6) |
| `mathri_asec_p0_x8` | ±[1, 1+π/2] | 206 / 22.4<br>(207 / 22.2) | 308 / 37.3<br>(308 / 37.4) | 307 / 37.4<br>(308 / 37.4) | 310 / 37.4<br>(308 / 37.3) |
| | All (log-uniform) | 107 / 9.9<br>(107 / 10.0) | 202 / 24.3<br>(202 / 24.2) | 201 / 24.2<br>(202 / 24.2) | 202 / 24.3<br>(202 / 24.3) |
| `mathri_asecf_cr` | ±[1, 1+π/2] | 148 / 53.7<br>(148 / 53.8) | 259 / 260<br>(258 / 260) | 259 / 260<br>(259 / 261) | 259 / 261<br>(259 / 263) |
| | All (log-uniform) | 48.4 / 31.2<br>(48.5 / 31.3) | 174 / 175<br>(174 / 174) | 175 / 176<br>(174 / 175) | 175 / 176<br>(175 / 175) |
| `mathri_asecf_cr_x4` | ±[1, 1+π/2] | 166 / 28.4<br>(165 / 28.4) | 270 / 68.6<br>(270 / 68.7) | 270 / 68.7<br>(270 / 68.6) | 271 / 68.7<br>(271 / 68.6) |
| | All (log-uniform) | 129 / 24.2<br>(130 / 24.2) | 233 / 59.5<br>(233 / 59.6) | 233 / 59.5<br>(233 / 59.5) | 234 / 59.6<br>(235 / 59.6) |
| `mathri_asecf_cr_x8` | ±[1, 1+π/2] | 234 / 24.2<br>(233 / 24.3) | 354 / 42.6<br>(353 / 42.7) | 354 / 42.8<br>(353 / 42.7) | 365 / 43.9<br>(364 / 44.0) |
| | All (log-uniform) | 211 / 21.5<br>(211 / 21.5) | 335 / 40.6<br>(335 / 40.6) | 335 / 40.4<br>(336 / 40.4) | 348 / 41.9<br>(348 / 42.1) |
| `mathri_asecf_cr_x16` | ±[1, 1+π/2] | 440 / 26.1<br>(441 / 26.0) | 577 / 35.1<br>(576 / 35.0) | 580 / 35.1<br>(578 / 35.3) | 588 / 35.9<br>(588 / 36.0) |
| | All (log-uniform) | 420 / 24.7<br>(420 / 24.9) | 556 / 34.1<br>(559 / 34.0) | 557 / 34.2<br>(560 / 34.2) | 568 / 34.4<br>(571 / 34.7) |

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
