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

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#acoth"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/acoth.ryzen-9700x.svg" alt="acoth on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#acoth"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/acoth.apple-m4.svg" alt="acoth on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#acothf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/acothf.ryzen-9700x.svg" alt="acothf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#acothf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/acothf.apple-m4.svg" alt="acothf on Apple M4" width="49%"></a>
</p>

## `mathri_acoth_p0`

`Mathri/Special/Acoth/F64/P0/Fn.lean`, with `a = |x|`, on the FMA-free double-double logarithm of `atanh_p0` (`log X + c`,
rounded once):

    1 < a < 3·2^25:   (log X + (T/X + e))/2     d = a - 1 (exact), q = 2/d rounded, X + T = 1 + q (exact)
    3·2^25 ≤ a:       1/a

The rounding of `q` alone would cost an ulp. Its residual `2 - q·d` is exact (Dekker's product), and
`e = (2 - q·d)/(d + 2)` is the first-order term of `log(1 + 2/d) - log(1 + q)`, right to about `2^-101`
(`Mathri.Real.log1p_recip`), so that only the last rounding counts.

## `mathri_acoth_p2`

With `a = |x|`, the binary64 program (`Mathri/Special/Acoth/F64/Fn.lean`) is

    1 < a < 2^53:   log1p(2/(a - 1))/2
    2^53 ≤ a:       1/a

on the FMA-free `log1p_p0`. `a - 1` is exact below `2^53`, so near `1`, where `1/a` would lose the accuracy
of `a - 1`, only the quotient is rounded. A relative error of the argument of `log(1 + ·)` is no larger in the
result (`Mathri.Real.SubHom.err`: the function is concave and `0` at `0`), so the quotient costs one ulp
and `log1p_p0` two at most (`Mathri.F64.near_ulp`). From `2^53` up `acoth a = 1/a` to `2^-53`, relative.

## `mathri_acothf_p0`

`log((x + 1)/(x - 1))/2` for `1 < |x| < 2^14` and `1/x` above, in binary64 in the caller's mode, rounded to nearest on its words, within an ulp in every mode with no axiom ([`Gen.lean`](../Mathri/Special/Acoth/F32/P0/Gen.lean)). One program, without FMA, serves every mode and every target.
