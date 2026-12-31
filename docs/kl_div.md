# `mathri_kl_divf_*` and `mathri_kl_div_*`: `kl_div(x, y) = x·log(x/y) - x + y`

The terms of the Kullback-Leibler divergence, for finite `x, y > 0`: never negative, and `0` only at `x = y`. The other
inputs follow SciPy's `kl_div`: `x = ±0` with `y ≥ 0` gives `y`, any other argument that is zero or negative gives
`+∞`, and NaN gives NaN. An infinite argument gives `+∞`, the limit, where the formula of SciPy gives a NaN (`∞ - ∞`)
for one infinite `y` or `x`; two infinities give NaN.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#kl_divf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/kl_divf.ryzen-9700x.svg" alt="kl_divf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#kl_divf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/kl_divf.apple-m4.svg" alt="kl_divf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#kl_div"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/kl_div.ryzen-9700x.svg" alt="kl_div on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#kl_div"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/kl_div.apple-m4.svg" alt="kl_div on Apple M4" width="49%"></a>
</p>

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
