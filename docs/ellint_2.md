# `mathri_ellint_2f_*`: the incomplete elliptic integral of the second kind

`ellint_2f(k, φ) = E(k, φ) = ∫₀^φ √(1 - k² sin²θ) dθ`, of the modulus `k` and the amplitude `φ`, in the order of C++17's `std::ellint_2` (`Mathri/Special/Ellint2/Spec.lean`): for `|k| ≤ 1` and any `φ`, even in `k` and odd in `φ`. A zero or infinite `φ` gives itself. `|k| > 1` and NaN give NaN.

| Name | Promise | Theorem | Axioms |
|---|---|---|---|
| `mathri_ellint_2f_pN`, `N ≥ 0` | within 2<sup>N</sup> ulp | `Mathri.Special.Ellint2.F32.P0.Gen.p0`, `p0NoFma` | none |

There is no `_cr` and no `_in`, as no search has decided the hard cases. The binary64 version has a page of its own ([ellint64.md](ellint64.md)).

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#ellint_2f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ellint_2f.ryzen-9700x.svg" alt="ellint_2f on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#ellint_2f"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/ellint_2f.apple-m4.svg" alt="ellint_2f on Apple M4" width="49%"></a>
</p>

## The program

That of [`ellint_1f`](ellint_1.md) around another core (`Mathri/Special/Ellint2/F32/Core.lean`), with three halvings, or six for `q = 1 - k² sin²φ < 0.05`:

    E/s = F/s - m s²·(S + 2^n·5√5/(W√W)·Q(s²/W))

with `s = sin φ`, `m = k²`. `S` is a sum with one term from each halving, `W = x + y + 3z` of the three numbers after the last, and `Q` a polynomial: Carlson's `R_D`. The second term takes at most a constant factor off the first. At `|k| = 1`, `E/s = 1`.

## The proof

As for [`ellint_1f`](ellint_1.md#the-proof): the halving and the series are proved for the integral itself, the core is within `4.6·10^-9` relatively, and the binary64 result within `2^-26`.

## Tests

`tests/ext_ellint.c`, against Gauss's descending transformation in MPFR, in the four rounding modes.
