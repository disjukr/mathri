# `mathri_asind_*`, `mathri_acosd_*`, `mathri_atand_*`: binary64 arc sine, arc cosine and arc tangent in degrees

`arcsin x`, `arccos x` and `arctan x` times `180/π`. `asind` and `acosd` give NaN outside `[-1, 1]`; `asind(±0)` and
`atand(±0)` are `±0`; `atand(±∞)` is exactly `±90`; NaN gives NaN. The binary32 functions are in [asindf.md](asindf.md).

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_asind_p0` | [-1, 1] | 71.9 / 14.3<br>(85.6 / 20.9) | 151 / 153<br>(165 / 166) | 151 / 153<br>(165 / 166) | 151 / 153<br>(165 / 166) |
| | All (log-uniform) | 10.8 / 4.9<br>(11.1 / 5.0) | 93.4 / 92.6<br>(92.7 / 92.8) | 93.4 / 92.7<br>(93.8 / 93.9) | 93.4 / 93.5<br>(93.7 / 92.8) |
| `mathri_asind_p0_x2` | [-1, 1] | 58.0 / 7.9<br>(71.5 / 10.9) | 140 / 70.8<br>(154 / 77.6) | 140 / 71.0<br>(154 / 77.5) | 140 / 70.6<br>(154 / 78.0) |
| | All (log-uniform) | 17.5 / 3.6<br>(18.2 / 3.7) | 104 / 51.8<br>(103 / 51.7) | 104 / 51.8<br>(103 / 51.7) | 104 / 51.8<br>(103 / 51.7) |
| `mathri_asind_p0_x4` | [-1, 1] | 84.9 / 8.4<br>(95.5 / 11.2) | 174 / 41.0<br>(188 / 44.5) | 174 / 41.0<br>(188 / 44.4) | 174 / 40.9<br>(188 / 45.9) |
| | All (log-uniform) | 45.8 / 4.9<br>(46.9 / 5.0) | 144 / 32.5<br>(145 / 32.7) | 144 / 32.5<br>(145 / 32.6) | 144 / 32.4<br>(145 / 32.6) |
| `mathri_asind_p0_x8` | [-1, 1] | 100 / 8.2<br>(120 / 10.9) | 196 / 23.4<br>(220 / 26.6) | 196 / 23.4<br>(221 / 26.5) | 196 / 23.5<br>(221 / 26.4) |
| | All (log-uniform) | 61.1 / 5.3<br>(64.1 / 5.7) | 172 / 20.3<br>(175 / 20.8) | 172 / 20.4<br>(175 / 20.8) | 172 / 20.3<br>(175 / 20.8) |
| `mathri_acosd_p0` | [-1, 1] | 72.0 / 16.8<br>(85.1 / 22.3) | 151 / 154<br>(165 / 166) | 151 / 154<br>(165 / 166) | 151 / 154<br>(165 / 166) |
| | All (log-uniform) | 6.2 / 5.8<br>(6.5 / 6.0) | 94.0 / 92.7<br>(94.5 / 93.3) | 92.8 / 92.7<br>(93.6 / 93.3) | 92.7 / 92.7<br>(93.5 / 93.4) |
| `mathri_acosd_p0_x2` | [-1, 1] | 58.3 / 8.4<br>(71.6 / 11.3) | 141 / 71.0<br>(153 / 77.7) | 141 / 70.7<br>(153 / 77.8) | 140 / 71.1<br>(153 / 77.8) |
| | All (log-uniform) | 21.8 / 4.7<br>(23.4 / 5.3) | 107 / 53.6<br>(108 / 53.9) | 107 / 53.6<br>(108 / 53.9) | 107 / 53.6<br>(108 / 53.9) |
| `mathri_acosd_p0_x4` | [-1, 1] | 86.6 / 8.9<br>(95.0 / 11.6) | 176 / 41.5<br>(188 / 44.4) | 177 / 41.2<br>(188 / 44.4) | 177 / 41.3<br>(188 / 44.5) |
| | All (log-uniform) | 55.5 / 6.4<br>(57.7 / 6.6) | 150 / 34.6<br>(152 / 35.0) | 150 / 34.3<br>(152 / 34.6) | 151 / 34.4<br>(152 / 34.6) |
| `mathri_acosd_p0_x8` | [-1, 1] | 105 / 8.7<br>(122 / 11.2) | 199 / 23.9<br>(218 / 26.3) | 199 / 23.9<br>(218 / 26.4) | 199 / 23.9<br>(219 / 26.3) |
| | All (log-uniform) | 79.8 / 7.3<br>(87.1 / 8.0) | 179 / 21.4<br>(186 / 22.3) | 179 / 21.4<br>(187 / 22.3) | 179 / 21.4<br>(186 / 22.3) |
| `mathri_atand_p0` | [-π/2, π/2] | 60.1 / 9.0<br>(68.2 / 9.9) | 142 / 141<br>(148 / 149) | 144 / 141<br>(148 / 149) | 144 / 141<br>(149 / 149) |
| | All (log-uniform) | 25.6 / 17.7<br>(26.0 / 17.7) | 109 / 110<br>(109 / 110) | 109 / 109<br>(110 / 110) | 109 / 109<br>(109 / 110) |
| `mathri_atand_p0_x2` | [-π/2, π/2] | 60.1 / 6.6<br>(65.4 / 7.4) | 143 / 72.4<br>(149 / 74.1) | 143 / 72.3<br>(147 / 74.1) | 143 / 72.4<br>(147 / 74.0) |
| | All (log-uniform) | 32.0 / 9.4<br>(32.5 / 9.5) | 113 / 56.7<br>(114 / 57.1) | 113 / 56.8<br>(113 / 57.1) | 113 / 56.7<br>(114 / 57.1) |
| `mathri_atand_p0_x4` | [-π/2, π/2] | 83.6 / 7.1<br>(89.8 / 8.2) | 177 / 41.7<br>(182 / 43.3) | 177 / 41.6<br>(182 / 43.2) | 177 / 41.6<br>(182 / 43.2) |
| | All (log-uniform) | 59.0 / 7.1<br>(60.6 / 7.2) | 152 / 34.7<br>(154 / 35.3) | 152 / 34.6<br>(154 / 35.7) | 151 / 34.8<br>(154 / 35.3) |
| `mathri_atand_p0_x8` | [-π/2, π/2] | 96.0 / 7.2<br>(96.5 / 7.6) | 192 / 22.9<br>(198 / 23.4) | 192 / 22.9<br>(198 / 23.4) | 192 / 22.9<br>(198 / 23.3) |
| | All (log-uniform) | 89.4 / 7.2<br>(88.4 / 7.3) | 190 / 22.3<br>(190 / 22.5) | 190 / 22.3<br>(189 / 22.5) | 191 / 22.3<br>(190 / 22.5) |

## `asind` and `acosd`

`mathri_asind_p0` and `mathri_acosd_p0` are within an ulp on `[-1, 1]`, with no axiom
(`Mathri.Special.ArcDeg.F64.asindF_spec`, `acosdF_spec`), with FMA and without. They reduce as
[`asinpi` and `acospi`](asinpi.md) do, with selects and no branch:

    result/180 = C + M·S(w),  S(w) = arcsin(√w)/(π·√w),  w ≤ 1/4

    asind    a = |x| < 1/2    C = 0      M = a               w = a²
             a ≥ 1/2          C = 1/2    M = -sqrt(2(1 - a))  w = (1 - a)/2
    acosd    a < 1/2          C = 1/2    M = -x              w = a²
             x ≥ 1/2          C = 0      M = sqrt(2(1 - a))   w = (1 - a)/2
             x ≤ -1/2         C = 1      M = -sqrt(2(1 - a))

The square root is `m + ml`, the rounded one and its correction. Multiplying the result of `asinpi` by 180 would round
twice; the kernel (`Mathri.Special.ArcDeg.F64.akD`) computes in degrees instead:

    h = 180·C                               exact
    p = mh·K                                exact: mh has the 26 leading bits of m, K has 27
    s = h + p
    s + (((h - s) + p + ((m - mh) + ml)·K) + m·g(w))

with `g(w)` near `180·S(w) - K`, a polynomial of degree 14. `K` is in the middle of the range of `180·S`, `[57.3, 60]`, so
that `|g| ≤ 1.36` and its roundings are small against the result. The tightest results are those of `asind` in `[30, 32)`,
where an ulp is the smallest against the size of `M`; there the sum before its last rounding is within `0.69·2^-56` of
`result/180`, and `0.71·2^-56` would do. The bounds are in
[`Mathri/Special/ArcDeg/F64/AsinKer.lean`](../Mathri/Special/ArcDeg/F64/AsinKer.lean), the arms in
[`AsinArc.lean`](../Mathri/Special/ArcDeg/F64/AsinArc.lean). The polynomial
([`AsinPoly.lean`](../Mathri/Special/ArcDeg/F64/AsinPoly.lean)) is written by `tools/gen_asind64.py`.

Outside the range of the core, `asind` is `x·RN(180/π)` below `2^-26`, and `acosd` is `90` below `2^-55`; `±1` give `±90`,
and `0` or `180`, exactly.

## `atand`

`mathri_atand_p0` is within an ulp on every finite input, with no axiom (`Mathri.Special.ArcDeg.F64.atandF_spec`), with
FMA and without:

    |x| < 2^-60            x·RN(180/π)
    2^-60 ≤ |x| < 2^54     the core
    otherwise              ±90; NaN for NaN

The core (`Mathri.Special.ArcDeg.F64.atanD`) has the reduction and the table of [`atanpi`](atanpi.md), `arctan(t)/π` in two
parts, and one path with selects:

    t = a rounded to 7 bits, 254 from 255 on, 0 below the table (a < 0.0039)
    z = (a - t)/(1 + a·t),  |z| < 1/127
    uh·c + (((u - uh) + e)·c + z·(k + z²·Q(z²)))

On the table `u + e` is its entry, `c = 180` and `k = RN(180/π)`; below it `u = a`, `e = 0`, `c` holds the 27 leading bits of
`180/π` and `k` the rest. `uh` has the 26 leading bits of `u`, so that `uh·c` is exact. The sum is within `2^-55` relatively
before its last rounding ([`AtanKer.lean`](../Mathri/Special/ArcDeg/F64/AtanKer.lean)): `z` is at most a hundredth of the
arc, and below the table `k` is below `2^-21`.

There is no `_cr` and no `_in`: they need a search of the hardest cases, which has not been made. At the other rational
values (`asind(0.5)`, `atand(1)`) the theorems promise an ulp.

## Tests

`tests/ext_arcdeg64.c` compares with MPFR's `asin`, `acos` and `atan` times `180/π` in the four rounding modes, scalar
and SPMD, on random inputs of every magnitude and around the limits of the paths (`tools/check_ext.py`).
