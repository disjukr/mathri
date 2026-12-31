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
| `mathri_sinmxf_p0` | [-π/2, π/2] | 37.9 / 5.2<br>(49.0 / 7.1) | 121 / 123<br>(133 / 134) | 120 / 123<br>(133 / 134) | 120 / 123<br>(133 / 134) |
| | All (log-uniform) | 37.9 / 5.2<br>(49.0 / 7.1) | 121 / 123<br>(133 / 134) | 120 / 123<br>(133 / 134) | 120 / 122<br>(133 / 134) |
| `mathri_sinmxf_p0_x4` | [-π/2, π/2] | 41.0 / 2.5<br>(54.2 / 3.7) | 127 / 31.8<br>(136 / 33.8) | 127 / 31.7<br>(136 / 33.8) | 127 / 31.8<br>(136 / 33.8) |
| | All (log-uniform) | 40.9 / 2.5<br>(54.2 / 3.7) | 127 / 31.8<br>(136 / 33.8) | 127 / 31.7<br>(136 / 33.8) | 127 / 31.8<br>(136 / 33.8) |
| `mathri_sinmxf_p0_x8` | [-π/2, π/2] | 64.3 / 2.5<br>(81.9 / 3.5) | 162 / 18.4<br>(199 / 23.5) | 161 / 18.4<br>(199 / 23.5) | 162 / 18.4<br>(199 / 23.5) |
| | All (log-uniform) | 64.3 / 2.5<br>(81.9 / 3.6) | 162 / 18.5<br>(199 / 23.5) | 162 / 18.5<br>(199 / 23.5) | 162 / 18.3<br>(199 / 23.5) |
| `mathri_sinmxf_p0_x16` | [-π/2, π/2] | 68.0 / 2.5<br>(85.8 / 3.4) | 183 / 10.7<br>(197 / 11.7) | 183 / 10.7<br>(196 / 11.8) | 183 / 10.7<br>(198 / 11.8) |
| | All (log-uniform) | 68.3 / 2.5<br>(85.8 / 3.4) | 182 / 10.7<br>(198 / 12.3) | 182 / 10.7<br>(198 / 12.4) | 182 / 10.7<br>(198 / 11.9) |
| pxfm `f_sinmx` | [-π/2, π/2] | 78.5 / 21.1 | 78.5 / 21.1 | 78.5 / 21.1 | 78.6 / 21.1 |
| | All (log-uniform) | 71.3 / 23.6 | 71.3 / 23.6 | 71.3 / 23.6 | 71.3 / 23.6 |
| `mathri_sinmx_p0` | [-π/2, π/2] | 34.1 / 6.1<br>(44.5 / 11.4) | 114 / 117<br>(128 / 129) | 114 / 117<br>(128 / 129) | 114 / 115<br>(128 / 129) |
| | All (log-uniform) | 28.0 / 10.6<br>(30.6 / 11.1) | 108 / 110<br>(111 / 112) | 108 / 110<br>(111 / 112) | 109 / 110<br>(111 / 112) |
| `mathri_sinmx_p0_x2` | [-π/2, π/2] | 35.4 / 4.3<br>(45.0 / 6.9) | 115 / 59.0<br>(127 / 66.6) | 115 / 59.0<br>(127 / 66.5) | 115 / 59.0<br>(126 / 66.6) |
| | All (log-uniform) | 46.7 / 13.0<br>(51.7 / 13.6) | 128 / 65.1<br>(132 / 67.3) | 128 / 65.2<br>(132 / 67.2) | 128 / 65.2<br>(132 / 67.2) |
| `mathri_sinmx_p0_x4` | [-π/2, π/2] | 57.9 / 4.5<br>(71.8 / 6.7) | 149 / 34.1<br>(161 / 38.1) | 149 / 34.1<br>(161 / 38.0) | 149 / 34.1<br>(161 / 38.0) |
| | All (log-uniform) | 95.3 / 13.8<br>(103 / 15.2) | 182 / 42.5<br>(192 / 45.3) | 182 / 42.4<br>(192 / 45.3) | 182 / 42.5<br>(192 / 45.3) |
| `mathri_sinmx_p0_x8` | [-π/2, π/2] | 69.1 / 4.1<br>(87.6 / 6.7) | 167 / 19.6<br>(184 / 22.0) | 167 / 19.5<br>(184 / 21.9) | 167 / 19.4<br>(184 / 21.9) |
| | All (log-uniform) | 135 / 13.2<br>(160 / 16.7) | 234 / 27.9<br>(264 / 32.1) | 234 / 28.0<br>(264 / 32.0) | 234 / 27.9<br>(264 / 32.1) |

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

Outside round-to-nearest, `mathri_sinmxf_p0` runs `mathri_sinmxf_p0_any`: in binary64 in the caller's mode, the program's polynomial `x³·U(x²)` below `2`, the sine of every mode minus `x` from `2` to `2^24`, and `-x` from there, rounded to nearest on its words, within an ulp in every mode with no axiom ([`Any.lean`](../Mathri/Special/Sinmx/F32/P0/Any.lean)).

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
