# `mathri_asindf_*`, `mathri_acosdf_*`, `mathri_atandf_*`: binary32 arc sine, arc cosine and arc tangent in degrees

## Timings

Measured as in [timings.md](timings.md). Black dots are the programs of Mathri, labelled with their accuracies, gray ones the other libraries. Each graph links to all timings of its function: in every rounding mode, with and without FMA, on vectors and on inputs of every magnitude.

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#acosdf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/acosdf.ryzen-9700x.svg" alt="acosdf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#acosdf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/acosdf.apple-m4.svg" alt="acosdf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#asindf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/asindf.ryzen-9700x.svg" alt="asindf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#asindf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/asindf.apple-m4.svg" alt="asindf on Apple M4" width="49%"></a>
</p>

<p>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=ryzen-9700x#atandf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/atandf.ryzen-9700x.svg" alt="atandf on AMD Ryzen 7 9700X" width="49%"></a>
<a href="https://lifthrasiir.github.io/mathri/speed/?cpu=apple-m4#atandf"><img src="https://lifthrasiir.github.io/mathri/speed/inserts/atandf.apple-m4.svg" alt="atandf on Apple M4" width="49%"></a>
</p>

## What is promised

`arcsin x`, `arccos x` and `arctan x` times `180/π`, faithful (`p0`: within 1 ulp), with no axiom. `asind` and `acosd` give NaN outside `[-1, 1]`. `asind(±0)` and `atand(±0)` are `±0`, and `atand(±∞)` is exactly `±90`. NaN gives NaN. The statements are `Mathri.Special.ArcDeg.AsinDSpec32`, `AcosDSpec32` and `AtanDSpec32` in [`Mathri/Special/ArcDeg/Spec.lean`](../Mathri/Special/ArcDeg/Spec.lean). At the other rational values (`asind(0.5)`, `atand(1)`) they promise 1 ulp; the tests find the exact value.

There is no `cr` and no `in` yet: they need a search of the hard cases, which has not been made.

## Programs

`RN32(g(x)·RN(180/π))` in binary64, where `g` is the faithful binary64 [`asin`, `acos` or `atan`](atan.md) without FMA, so one program serves both kinds of targets. The value before the last rounding is within `2^-48` relative of the exact one (`Mathri/Special/ArcDeg/F32/P0/Fn.lean`).

## Tests

[`tests/ext_arcdeg.c`](../tests/ext_arcdeg.c) compares every name and its SPMD versions with MPFR's `mpfr_asinu`, `mpfr_acosu` and `mpfr_atanu`, in the four rounding modes.
