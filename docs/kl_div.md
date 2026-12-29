# `mathri_kl_divf_*` and `mathri_kl_div_*`: `kl_div(x, y) = x·log(x/y) - x + y`

The terms of the Kullback-Leibler divergence, for finite `x, y > 0`: never negative, and `0` only at `x = y`. The other
inputs follow SciPy's `kl_div`: `x = ±0` with `y ≥ 0` gives `y`, any other argument that is zero or negative gives
`+∞`, and NaN gives NaN. An infinite argument gives `+∞`, the limit, where the formula of SciPy gives a NaN (`∞ - ∞`)
for one infinite `y` or `x`; two infinities give NaN.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_kl_divf_p0` | (0, π/2]² | 54.0 / 9.8<br>(59.5 / 10.8) | 137 / 136<br>(139 / 140) | 137 / 136<br>(140 / 140) | 137 / 136<br>(140 / 140) |
| | All (log-uniform) | 51.5 / 7.0<br>(57.0 / 8.0) | 136 / 135<br>(140 / 139) | 136 / 135<br>(139 / 139) | 136 / 135<br>(138 / 139) |
| `mathri_kl_divf_p0_x4` | (0, π/2]² | 69.1 / 8.4<br>(75.7 / 8.9) | 154 / 38.5<br>(162 / 40.4) | 154 / 38.5<br>(162 / 40.4) | 152 / 38.5<br>(162 / 40.4) |
| | All (log-uniform) | 64.3 / 6.0<br>(70.3 / 6.7) | 145 / 37.1<br>(158 / 39.4) | 148 / 37.2<br>(158 / 39.5) | 146 / 37.1<br>(158 / 39.4) |
| `mathri_kl_divf_p0_x8` | (0, π/2]² | 109 / 8.7<br>(115 / 9.0) | 206 / 24.3<br>(211 / 24.8) | 205 / 24.3<br>(208 / 24.8) | 205 / 24.3<br>(208 / 24.8) |
| | All (log-uniform) | 94.5 / 5.9<br>(102 / 6.9) | 189 / 22.2<br>(198 / 23.2) | 189 / 22.2<br>(197 / 23.3) | 189 / 22.2<br>(199 / 23.4) |
| `mathri_kl_divf_p0_x16` | (0, π/2]² | 146 / 8.3<br>(165 / 9.7) | 265 / 15.8<br>(285 / 17.1) | 265 / 15.9<br>(286 / 17.1) | 266 / 15.8<br>(284 / 17.2) |
| | All (log-uniform) | 114 / 6.0<br>(122 / 6.6) | 234 / 14.0<br>(245 / 14.7) | 234 / 13.9<br>(245 / 14.7) | 234 / 13.9<br>(246 / 14.7) |
| `mathri_kl_div_p0` | (0, π/2]² | 84.1 / 22.0<br>(106 / 39.1) | 168 / 171<br>(190 / 191) | 170 / 174<br>(187 / 189) | 168 / 171<br>(186 / 189) |
| | All (log-uniform) | 80.7 / 46.9<br>(93.5 / 55.8) | 170 / 169<br>(184 / 185) | 171 / 171<br>(183 / 183) | 169 / 169<br>(183 / 183) |
| `mathri_kl_div_p0_x2` | (0, π/2]² | 91.9 / 16.6<br>(105 / 25.7) | 176 / 89.0<br>(191 / 95.9) | 180 / 88.9<br>(188 / 95.4) | 175 / 88.5<br>(189 / 95.6) |
| | All (log-uniform) | 160 / 52.0<br>(181 / 61.8) | 247 / 124<br>(273 / 136) | 251 / 124<br>(269 / 134) | 248 / 124<br>(270 / 134) |
| `mathri_kl_div_p0_x4` | (0, π/2]² | 120 / 17.0<br>(147 / 26.0) | 213 / 51.4<br>(241 / 59.0) | 214 / 52.3<br>(241 / 58.4) | 213 / 51.5<br>(242 / 58.7) |
| | All (log-uniform) | 281 / 56.1<br>(325 / 66.3) | 389 / 93.8<br>(434 / 106) | 388 / 94.5<br>(435 / 105) | 389 / 93.6<br>(434 / 106) |
| `mathri_kl_div_p0_x8` | (0, π/2]² | 156 / 16.8<br>(230 / 25.2) | 268 / 33.3<br>(346 / 43.0) | 270 / 33.7<br>(346 / 42.5) | 268 / 33.3<br>(345 / 42.6) |
| | All (log-uniform) | 513 / 61.1<br>(600 / 71.5) | 642 / 79.8<br>(723 / 90.6) | 640 / 80.4<br>(723 / 90.2) | 638 / 79.9<br>(722 / 90.3) |

## The programs

They are those of [`rel_entr`](rel_entr.md) (`Mathri/Special/RelEntr`) less `d = x - y`. `mathri_kl_divf_p0` and
`mathri_kl_div_p0` are within an ulp on all finite `x, y > 0`, or `+∞` where a value within an ulp of the result is
past the largest finite one. No axiom.

Near `x = y` the function is about `d²/(2x)`: `x·log(x/y)` and `x - y` cancel, and the rounding of `x/y` alone would
spoil the result. The binary32 program computes, in binary64,

    16·|d| ≤ x    w = d/x,  (d·w)·q(w)            q(w) = (-log(1 - w) - w)/w², a polynomial
    otherwise     x·log(x/y) - d

and the binary64 program

    32·|d| ≤ x    w = d/x, p = d·w:   p/2 + (p·w·q(w) + (e - w·r)/2)    e = d·w - p, r = w·x - d
    otherwise     P + t from `rel_entr`:   P - d and the errors of that difference and of d, then t

* In the first line of the binary64 program every factor is rounded, so the errors of `p` and `w` are computed, with
  FMA or Dekker's product, and added to the small terms. The last sum is then within `0.36·2^-53` relatively before it
  rounds.
* In the second line `kl_div` can be 65 times smaller than `x·|log(x/y)|`. `P`, the error of `P` and the logarithm's low
  part are close enough for that.
* From `y ≥ 2^60·x` on the result is `y`.

The scalings of the other arguments are those of `rel_entr`.

At `x = y` the result is `+0`; the tests check it, as they do that no result is negative. The theorem gives both only as
the promise of an ulp does.

There is no `_cr` and no `_in` in either format: pairs of arguments are too many to search for the hard cases.

## Tests

`tests/ext_kl_div.c` does what [`tests/ext_rel_entr.c`](rel_entr.md#tests) does, and `x = y` besides.
