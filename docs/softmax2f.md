# `mathri_softmax2f_*`: binary32 `softmax2`

`softmax2(x, y) = e^x/(e^x + e^y)`, the first component of the softmax of two values, for every pair
of finite inputs. The infinite inputs take the limits: `x = +∞` or `y = -∞` gives `1`, `x = -∞` or
`y = +∞` gives `+0`; two equal infinities have no limit and give NaN, as does a NaN.

There is no `_cr` and no `_in`: they would rest on a search of the hard cases over the 2<sup>64</sup>
pairs of inputs, which nobody has run.

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#softmax2f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/softmax2f.ryzen-9700x.svg" alt="softmax2f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#softmax2f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/softmax2f.apple-m4.svg" alt="softmax2f on Apple M4" width="49%"></a>
</p>

## `mathri_softmax2f_p0`

Within one ulp, with no axiom (`Mathri/Special/Softmax2/F32/Fn.lean`, proof `P0/Spec.lean`). In binary64,

    d = RN(y - x), clamped to [-200, 200]
    R = 1/(1 + exp(d))

rounded once to binary32. `exp` is the body of `mathri_exp_p1`, within 2 ulp; without FMA, of its
FMA-free variant.

With `D = y - x` the result is `s = 1/(1 + e^D)`:

* `d` is `D` within `2^-44`, which moves `s` by at most `2^-43·s`; beyond the clamp both are past
  `±199`, where `s` is within `2^-199` of 0 or 1 (`sg_clamp`);
* `exp`, the sum and the quotient add less than `2^-48·s` (`sm2_div`).

So `R` is within `2^-26·s + 2^-152` of `s`, less than half an ulp, and the last rounding ends within
one (`Mathri.F32.rnd_close`), in the subnormal range too.

Outside round-to-nearest, `mathri_softmax2f_p0` runs `mathri_softmax2f_p0_any`: the same program with `exp`'s table and polynomial of every mode, in binary64 in the caller's mode, rounded to nearest on its words, within an ulp in every mode with no axiom ([`Any.lean`](../Mathri/Special/Softmax2/F32/P0/Any.lean)).
