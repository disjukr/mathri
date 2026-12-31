# `mathri_kl_divf_*` and `mathri_kl_div_*`: `kl_div(x, y) = x·log(x/y) - x + y`

The terms of the Kullback-Leibler divergence, for finite `x, y > 0`: never negative, and `0` only at `x = y`. The other
inputs follow SciPy's `kl_div`: `x = ±0` with `y ≥ 0` gives `y`, any other argument that is zero or negative gives
`+∞`, and NaN gives NaN. An infinite argument gives `+∞`, the limit, where the formula of SciPy gives a NaN (`∞ - ∞`)
for one infinite `y` or `x`; two infinities give NaN.

## Timings

On an Apple M4, measured as in [timings.md](timings.md), latency / throughput in core cycles. Each Mathri cell gives the program with FMA and, in parentheses, its FMA-free variant (— where that build has none), each library's cell its only timing: in round-to-nearest (RN), round-down (RD), round-up (RU) and round-toward-zero (RZ).

| Function | Domain | RN | RD | RU | RZ |
|---|---|---|---|---|---|
| `mathri_kl_divf_p0` | (0, π/2]² | 54.0 / 9.5<br>(59.1 / 10.7) | 137 / 137<br>(139 / 140) | 137 / 137<br>(139 / 140) | 137 / 137<br>(139 / 140) |
| | All (log-uniform) | 51.6 / 7.0<br>(57.2 / 8.1) | 136 / 136<br>(138 / 139) | 136 / 135<br>(138 / 139) | 136 / 136<br>(138 / 139) |
| `mathri_kl_divf_p0_x4` | (0, π/2]² | 68.6 / 8.3<br>(75.5 / 8.9) | 153 / 39.4<br>(160 / 41.0) | 153 / 39.5<br>(160 / 40.9) | 153 / 39.4<br>(160 / 40.7) |
| | All (log-uniform) | 63.9 / 5.9<br>(70.6 / 6.6) | 147 / 37.5<br>(155 / 39.6) | 147 / 37.5<br>(155 / 39.9) | 147 / 37.6<br>(155 / 39.9) |
| `mathri_kl_divf_p0_x8` | (0, π/2]² | 101 / 8.0<br>(112 / 9.5) | 196 / 23.1<br>(207 / 24.5) | 197 / 23.2<br>(207 / 24.5) | 197 / 23.2<br>(207 / 24.5) |
| | All (log-uniform) | 89.4 / 5.8<br>(95.8 / 6.5) | 184 / 21.5<br>(188 / 22.1) | 184 / 21.7<br>(188 / 22.1) | 183 / 21.7<br>(188 / 22.1) |
| `mathri_kl_divf_p0_x16` | (0, π/2]² | 150 / 8.2<br>(157 / 9.2) | 259 / 15.7<br>(285 / 17.4) | 260 / 15.7<br>(285 / 17.3) | 260 / 15.7<br>(285 / 17.3) |
| | All (log-uniform) | 122 / 5.8<br>(131 / 6.7) | 236 / 14.2<br>(247 / 14.9) | 236 / 14.2<br>(247 / 15.0) | 236 / 14.3<br>(246 / 15.0) |
| `mathri_kl_div_p0` | (0, π/2]² | 84.1 / 21.4<br>(104 / 38.5) | 169 / 171<br>(188 / 191) | 168 / 170<br>(187 / 191) | 168 / 170<br>(188 / 191) |
| | All (log-uniform) | 79.8 / 44.9<br>(92.3 / 52.9) | 172 / 170<br>(183 / 182) | 170 / 169<br>(183 / 182) | 169 / 169<br>(184 / 182) |
| `mathri_kl_div_p0_x2` | (0, π/2]² | 92.0 / 16.4<br>(105 / 25.6) | 180 / 90.2<br>(188 / 97.1) | 177 / 89.5<br>(187 / 96.9) | 176 / 88.9<br>(187 / 96.9) |
| | All (log-uniform) | 160 / 51.8<br>(181 / 61.2) | 254 / 129<br>(268 / 138) | 249 / 127<br>(267 / 137) | 248 / 127<br>(268 / 138) |
| `mathri_kl_div_p0_x4` | (0, π/2]² | 119 / 16.3<br>(152 / 26.0) | 213 / 52.0<br>(245 / 59.1) | 213 / 51.0<br>(245 / 59.2) | 213 / 50.6<br>(245 / 59.1) |
| | All (log-uniform) | 291 / 56.4<br>(336 / 66.4) | 388 / 95.4<br>(434 / 105) | 389 / 94.4<br>(434 / 105) | 389 / 93.8<br>(434 / 105) |
| `mathri_kl_div_p0_x8` | (0, π/2]² | 156 / 15.9<br>(226 / 25.0) | 262 / 32.3<br>(339 / 41.5) | 262 / 32.0<br>(339 / 41.5) | 263 / 31.9<br>(339 / 41.6) |
| | All (log-uniform) | 523 / 61.0<br>(617 / 71.8) | 645 / 80.2<br>(742 / 92.1) | 645 / 80.0<br>(742 / 92.0) | 643 / 79.7<br>(739 / 91.7) |

## The programs

They are those of [`rel_entr`](rel_entr.md) (`Mathri/Special/RelEntr`) less `d = x - y`. `mathri_kl_divf_p0` and
`mathri_kl_div_p0` are within an ulp on all finite `x, y > 0`, or `+∞` where a value within an ulp of the result is
past the largest finite one. No axiom.

Near `x = y` the function is about `d²/(2x)`: `x·log(x/y)` and `x - y` cancel, and the rounding of `x/y` alone would
spoil the result. The binary32 program computes, in binary64,

    16·|d| ≤ x    w = d/x,  (d·w)·q(w)            q(w) = (-log(1 - w) - w)/w², a polynomial
    otherwise     x·log(x/y) - d

Outside round-to-nearest a program of the caller's mode runs, within an ulp too, with no change of the mode
(`Mathri/Special/RelEntr/F32/P0/Any.lean`): in binary64 in that mode, rounded to nearest on its words,

    1024·|d| > x    x·log(x/y) - d
    otherwise       w = d/x,  (d·w)·(1/2 + w/3 + w²/4)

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
