# `mathri_sinmxf_*` and `mathri_sinmx_*`: `sinmx(x) = sin(x) - x`

`sin x - x` is `-x³/6` near `0`, where the subtraction of a computed `sin x` would lose every bit, and about `-x` for a
large `|x|`. It is accurate relatively however small the result is. The function is odd: `±0` give `∓0`, the sign of
every other result, and so does an `x` whose value rounds to zero; `±∞` give `∓∞`, the limits; NaN gives NaN.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| pxfm `f_sinmxf` | [-π/2, π/2] | 49.7 / 8.9 | 49.7 / 8.9 | 49.7 / 8.9 | 49.7 / 8.9 |
| | All (log-uniform) | 66.2 / 24.9 | 66.2 / 25.0 | 66.3 / 25.0 | 66.3 / 24.9 |
| `mathri_sinmxf_p0` | [-π/2, π/2] | 38.0 / 5.1<br>(49.1 / 7.0) | 120 / 120<br>(133 / 133) | 122 / 122<br>(133 / 134) | 122 / 124<br>(133 / 134) |
| | All (log-uniform) | 38.0 / 5.1<br>(49.0 / 7.0) | 120 / 120<br>(133 / 134) | 122 / 122<br>(133 / 133) | 122 / 122<br>(130 / 131) |
| `mathri_sinmxf_p0_x4` | [-π/2, π/2] | 42.7 / 2.7<br>(55.0 / 3.9) | 122 / 31.3<br>(135 / 34.2) | 123 / 31.3<br>(136 / 34.3) | 123 / 31.3<br>(135 / 34.3) |
| | All (log-uniform) | 42.7 / 2.7<br>(54.9 / 3.8) | 123 / 30.6<br>(135 / 34.3) | 123 / 30.6<br>(135 / 34.3) | 123 / 31.3<br>(136 / 34.3) |
| `mathri_sinmxf_p0_x8` | [-π/2, π/2] | 66.6 / 2.8<br>(80.7 / 3.9) | 158 / 18.6<br>(170 / 20.4) | 158 / 18.6<br>(170 / 20.4) | 158 / 18.6<br>(170 / 20.3) |
| | All (log-uniform) | 66.7 / 2.8<br>(80.7 / 3.9) | 158 / 18.6<br>(170 / 20.4) | 158 / 18.6<br>(170 / 20.4) | 158 / 18.6<br>(170 / 20.4) |
| `mathri_sinmxf_p0_x16` | [-π/2, π/2] | 70.8 / 2.8<br>(87.0 / 3.6) | 176 / 10.4<br>(194 / 12.1) | 176 / 10.5<br>(196 / 11.9) | 176 / 10.5<br>(197 / 12.0) |
| | All (log-uniform) | 70.8 / 2.8<br>(87.1 / 3.6) | 176 / 10.5<br>(194 / 11.8) | 176 / 10.5<br>(194 / 12.1) | 176 / 10.5<br>(196 / 12.0) |
| pxfm `f_sinmx` | [-π/2, π/2] | 78.5 / 21.1 | 78.5 / 21.1 | 78.5 / 21.1 | 78.6 / 21.1 |
| | All (log-uniform) | 71.3 / 23.6 | 71.3 / 23.6 | 71.3 / 23.6 | 71.3 / 23.6 |
| `mathri_sinmx_p0` | [-π/2, π/2] | 34.4 / 6.1<br>(44.8 / 11.3) | 114 / 116<br>(128 / 127) | 114 / 115<br>(128 / 127) | 114 / 115<br>(128 / 129) |
| | All (log-uniform) | 27.9 / 10.7<br>(30.6 / 11.2) | 108 / 109<br>(111 / 112) | 108 / 109<br>(111 / 112) | 108 / 109<br>(111 / 112) |
| `mathri_sinmx_p0_x2` | [-π/2, π/2] | 35.5 / 4.2<br>(45.0 / 6.8) | 116 / 59.0<br>(127 / 64.5) | 114 / 58.0<br>(127 / 64.6) | 115 / 57.6<br>(127 / 64.6) |
| | All (log-uniform) | 46.0 / 13.5<br>(51.8 / 13.9) | 127 / 65.1<br>(132 / 67.1) | 127 / 65.0<br>(132 / 67.1) | 127 / 65.1<br>(132 / 67.1) |
| `mathri_sinmx_p0_x4` | [-π/2, π/2] | 58.3 / 4.8<br>(70.8 / 7.5) | 149 / 34.0<br>(162 / 38.4) | 149 / 34.0<br>(163 / 38.5) | 149 / 34.1<br>(163 / 38.5) |
| | All (log-uniform) | 98.8 / 14.6<br>(107 / 16.4) | 186 / 43.3<br>(197 / 46.3) | 186 / 43.2<br>(198 / 46.2) | 186 / 43.2<br>(198 / 46.2) |
| `mathri_sinmx_p0_x8` | [-π/2, π/2] | 67.9 / 4.4<br>(88.8 / 7.2) | 168 / 19.6<br>(187 / 22.2) | 169 / 19.7<br>(187 / 22.3) | 168 / 19.6<br>(188 / 22.3) |
| | All (log-uniform) | 136 / 13.8<br>(164 / 17.4) | 237 / 28.4<br>(267 / 32.5) | 236 / 28.4<br>(267 / 32.5) | 236 / 28.3<br>(267 / 32.5) |

## The binary32 program

`mathri_sinmxf_p0` (`Mathri/Special/Sinmx/F32/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Sinmx.F32.sFn_spec`). In binary64, with or without FMA:

    |x| < 2^24   round(-2πk + r³·U(r²))    r = x - 2πk, k = round(x/(2π)), U of degree 5 near (sin r - r)/r³
    otherwise    -x                        |sin x| is at most an ulp

`sin x - x = (sin r - r) - 2πk`. For `|x| ≤ 3`, `k` is `0` and `r` is `x`, exactly, so that nothing cancels and the value
before its one rounding is within `2^-26` relatively, subnormal results included. Beyond, the result is above `2`, and
the errors of the reduction and of the polynomial are small against it. Both are `uV_err` in
[`Mathri/Special/Sinmx/F32/Ker.lean`](../Mathri/Special/Sinmx/F32/Ker.lean). The two rows are computed side by side and
one is selected: there is no branch.

## The binary64 program

`mathri_sinmx_p0` (`Mathri/Special/Sinmx/F64/Fn.lean`) is within an ulp on every finite input, with no axiom
(`Mathri.Special.Sinmx.F64.sFn_spec`):

    2^-330 ≤ |x| < 2       x³·S(x²)            S of degree 9 near (sin x - x)/x³, its first coefficients in two parts
    2 ≤ |x| < 2^53         sin x - x           sin x by `mathri_sin_p0`
    2^-360 ≤ |x| < 2^-330  the first at x·2^290, scaled back
    |x| < 2^-360           ∓0                  the value is below half the least subnormal
    otherwise              -x                  |sin x| is at most an ulp

* The kernel splits `S(x²)` into a head `s` and a tail and gets `x³·s` exactly in two parts, so that only the last
  addition rounds by much. With FMA the two parts come from the rounding errors of `x²` and of `x²·s`; without it from
  the 14 leading bits of `x`, whose cube times `s` is exact
  ([`Mathri/Special/Sinmx/F64/Ker.lean`](../Mathri/Special/Sinmx/F64/Ker.lean)).
* From `2` on `|sin x - x|` is above `1`, and the error of a faithful `sin x`, below `1`, is at most half an ulp of the
  difference; the subtraction adds half an ulp.

The polynomials of both programs are in [`Mathri/Special/Sinmx/Data.lean`](../Mathri/Special/Sinmx/Data.lean), written by
`tools/gen_sinmx.py`; the kernel of Lean checks their distance to the Taylor polynomials.

There is no `_cr` and no `_in` in either format: they need a search of the hardest cases, which has not been made.

## Tests

`tests/ext_sinmx.c` compares with MPFR (`sin x - x` with the cancelled bits added to the precision) in the four
rounding modes, scalar and SPMD, on random inputs of every magnitude (`tools/check_ext.py`).
