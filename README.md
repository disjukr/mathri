# 🏮 Mathri: Festive Mathematical Library 🎆

**Mathri** is a mathematical library (libm) designed for the verifiable correctness and maximal applicability. In the current iteration, Mathri aims to provide [Lean](https://lean-lang.org/)-verified implementations of elementary functions with different speed-precision trade-offs.

The name "mathri" is named after _[matsuri](https://en.wikipedia.org/wiki/Japanese_festivals)_ and is a parody of [inari](https://github.com/unageek/inari), a Rust **in**terval **ari**thmetic library named after _[Inari](https://en.wikipedia.org/wiki/Inari\_%C5%8Ckami)_. What a terrible pun---sorry.

## Usage

```c
#include "mathri.h"

        float mathri_sinf_p3(float x);
//                   ---- --
//                    |    |
//                    |    +------ Logarithmic precision, ±2^3 ulps
//    Function name --+
//                    |    +------ Correctly rounded
//                    |    |  +--- Lane count, if vectorized
//                   _|__ _| _|_
mathri_f32x16 mathri_sinf_cr_x16(mathri_f32x16 x);
```

Naming rules:

* Every function starts with `mathri_` to avoid conflicts.
* The following function name is the ISO C name where there is one, and otherwise the usual one (of C++17, SciPy or Cephes). For example, `sin` is a sine function for binary64 and `sinf` is one for binary32.
* The precision suffix follows: `_cr` (correctly rounded), `_in` (interval variant) or `_pN` (maximum error ±2<sup>N</sup> ulps).
* A final `_xN` is the SPMD version on vectors of N lanes (see below): `_x4`, `_x8`, `_x16` for binary32 and `_x2`, `_x4`, `_x8` for binary64, i.e. 128-, 256- and 512-bit vectors.

Each function can be described with a long ladder with increasingly inaccurate programs in-between. The correctly rounded `_cr` is at the bottom, `_p0` is one step higher (conventionally reserved for faithful rounding), and `_p1`, `_p2` and so on are placed increasingly higher, up to 22 (binary32) or 51 (binary64) because no bits would be correct beyond that. Each step pointed by `_pN` is dense and runs the most inaccurate program at that step or lower; if there are only `_p0`, `_p7` and `_p20` programs, `_p1` through `_p6` would be same as `_p0` and `_p8` through `_p19` would be same as `_p7` and so on. This allows for the ABI stability because any update to programs and ladder is completely hidden from the public interface. `abi/exports.txt` and, for the special functions, `abi/exports_special.txt` list every public name; the printers fail if one would disappear.

Interval variants, `_in`, are out of ladders and compute useful bounds `[lo, hi]` of the exact result: `lo ≤ f(x) ≤ hi`. Bounds are represented by the structure `mathri_<valuetype>_in` with two fields `lo` and `hi` of that value type. Any resulting bounds are guaranteed to be at most 1 ulp wide if finite, and are either [max finite, +∞], [+∞, +∞], [-∞, min finite], [-∞, -∞] or [NaN, NaN] if non-finite. For finite results, it can be thought that they essentially compute the two directed roundings of the exact result at once. Exact values `v` give tight bounds `[v, v]`.

All functions keep their contracts in any standard IEEE 754 rounding mode: round-to-nearest-even (RN), round-down (RD), round-up (RU) and round-to-zero (RZ). In particular `_cr` always returns *the* exact result rounded accordingly. The scalar correctly rounded functions (`_cr`) raise the exceptions ISO C Annex F requires, but may also raise inexact or underflow when not required; the flags of `_pN`, `_in` and the vectorized functions are unspecified. In absolutely no circumstances `errno` is set. There is also absolutely no guarantee about the choice of implementations---for example, vectorized implementations sometimes differ from their scalar counterparts (typically for performance). FMA (fused multiply-add) is recommended but not required; any function requiring FMA has an FMA-free alternative path.

When `MATHRI_IMPLS` is set to 1 (typically for tests), `mathri.h` also declares every internal implementation function as `mathri_impl_<func>_<prec>` and also two tables `mathri_impls` and `mathri_exports`. They can be used to enumerate all available implementations for given function.

## Functions

`mathri.h` declares the functions in this table. The [special](#special-functions) and [complex functions](#complex-functions) have headers of their own.

| Function | Best libm | `_cr` | `_p0` | `_in` | Assumptions for `_cr` |
|----------|-------------|-------|-------|-------|-----------------------|
| **[`acos`](docs/atan.md)** | 58.0ᵖ / 14.8ᵖ | 48.3 / 15.2 | 44.0 / 9.9 | 92.8 / 35.9 | [`acos_tmd`](Mathri/Atan/F64/CR/TMD.lean#L48) |
| **[`acosf`](docs/atanf.md)** | 41.6ᶜ / 16.9ᶜ | 44.8 / 8.5 | 40.8 / 6.1 | 59.4 / 9.8 | ([`acosf_cell`](Mathri/Atan/F32/CR/CellPoly/TMD.lean#L169)) |
| **[`acosh`](docs/asinh.md)** | 68.3ᵖ / 14.3ᵖ | 64.6 / 15.3 | 63.0 / 12.4 | 68.4 / 15.9 | [`acosh_tmd`](Mathri/Asinh/F64/CR/AcoshTMD.lean#L39) |
| **[`acoshf`](docs/asinhf.md)** | 43.7ᵃ / 6.2ᵃ | 36.2 / 5.0 | 36.2 / 5.0 | 51.1 / 8.4 | ([`acoshf_cell`](Mathri/Asinh/F32/CR/CellPoly/TMD.lean#L384)) |
| **[`acospi`](docs/acospi.md)** | 62.0ᵖ / 16.2ᵖ | 57.2 / 22.6 | 64.1 / 16.2 | 61.1 / 22.3 | [`acospi_tmd`](Mathri/Atanpi/F64/CR/TMD.lean#L78), [`acospi_in_tmd`](Mathri/Atanpi/F64/IN/TMD.lean#L68) |
| **[`acospif`](docs/acospif.md)** | 40.6ᶜ / 7.8ᶜ | 45.6 / 8.5 | 45.6 / 8.5 | 59.1 / 10.9 | ([`acospif_cell`](Mathri/Atanpi/F32/CR/AcosTMD.lean#L127)) |
| **[`asin`](docs/atan.md)** | 61.7ᵖ / 12.9ᵖ | 50.4 / 16.6 | 43.6 / 9.6 | 93.3 / 34.1 | [`asin_tmd`](Mathri/Atan/F64/CR/TMD.lean#L45) |
| **[`asinf`](docs/atanf.md)** | 40.9ᶜ / 16.4ᶜ | 45.9 / 8.5 | 39.0 / 5.1 | 60.1 / 9.5 | ([`asinf_cell`](Mathri/Atan/F32/CR/CellPoly/TMD.lean#L111)) |
| **[`asinh`](docs/asinh.md)** | 69.3ᵖ / 16.9ᵖ | 65.8 / 14.6 | 63.9 / 11.3 | 68.3 / 15.9 | [`asinh_tmd`](Mathri/Asinh/F64/CR/TMD.lean#L40) |
| **[`asinhf`](docs/asinhf.md)** | 48.2ᵃ / 11.0ᵃ | 41.5 / 7.2 | 64.9 / 7.1 | 54.1 / 10.1 | ([`asinhf_cell`](Mathri/Asinh/F32/CR/CellPoly/TMD.lean#L222)) |
| **[`asinpi`](docs/asinpi.md)** | 64.8ᵖ / 15.6ᵖ | 57.9 / 20.6 | 64.0 / 13.8 | 61.2 / 21.1 | [`asinpi_tmd`](Mathri/Atanpi/F64/CR/TMD.lean#L75), [`asinpi_in_tmd`](Mathri/Atanpi/F64/IN/TMD.lean#L63) |
| **[`asinpif`](docs/asinpif.md)** | 40.5ᶜ / 7.8ᶜ | 46.6 / 8.5 | 46.6 / 8.5 | 60.2 / 10.0 | ([`asinpif_cell`](Mathri/Atanpi/F32/CR/AsinTMD.lean#L282)) |
| **[`atan`](docs/atan.md)** | 60.4ᵖ / 10.3ᵖ | 55.6 / 9.1 | 43.8 / 9.5 | 61.6 / 15.2 | [`atan_tmd`](Mathri/Atan/F64/CR/TMD.lean#L42) |
| **[`atan2`](docs/atan2.md)** | 68.7ᵖ / 17.1ᵖ | 70.8 / 18.9 | 67.3 / 10.7 | 77.1 / 25.8 | [`atan2_tmd`](Mathri/Atan2/F64/CR/TMD.lean#L43) |
| **[`atan2f`](docs/atan2f.md)** | 58.2ᴹ / 8.7ᵖ | 54.0 / 8.2 | 48.8 / 8.0 | 69.5 / 12.2 | [`atan2f_tmd`](Mathri/Atan2/F32/CR/TMD.lean#L40) |
| **[`atan2pi`](docs/atan2pi.md)** | 71.9ᵖ / 18.7ᵖ | 73.1 / 20.9 | 69.3 / 11.0 | 78.9 / 26.8 | [`atan2pi_tmd`](Mathri/Atanpi/F64/CR/TMD.lean#L82), [`atan2pi_in_tmd`](Mathri/Atanpi/F64/IN/TMD.lean#L73) |
| **[`atan2pif`](docs/atan2pif.md)** | 57.5ᴹ / 8.8ᵖ | 54.1 / 8.2 | 48.8 / 8.0 | 81.7 / 27.6 | ([`atan2pif_tmd`](Mathri/Atanpi/F32/CR/Atan2TMD.lean#L47)) |
| **[`atanf`](docs/atanf.md)** | 48.1ᵃ / 6.0ᵖ | 50.5 / 7.7 | 38.1 / 5.4 | 84.1 / 8.7 | ([`atanf_cell`](Mathri/Atan/F32/CR/CellPoly/TMD.lean#L76)) |
| **[`atanh`](docs/asinh.md)** | 69.3ᵖ / 17.6ᵖ | 54.5 / 13.5 | 54.0 / 10.5 | 59.0 / 14.1 | [`atanh_tmd`](Mathri/Asinh/F64/CR/AtanhTMD.lean#L44) |
| **[`atanhf`](docs/asinhf.md)** | 47.1ᶜ / 9.1ᵖ | 50.3 / 6.7 | 50.3 / 6.7 | 67.3 / 10.7 | ([`atanhf_cell`](Mathri/Asinh/F32/CR/CellPoly/TMD.lean#L415)) |
| **[`atanpi`](docs/atanpi.md)** | 64.4ᵖ / 11.6ᵖ | 55.7 / 10.3 | 54.1 / 7.1 | 61.3 / 14.6 | [`atanpi_tmd`](Mathri/Atanpi/F64/CR/TMD.lean#L72), [`atanpi_in_tmd`](Mathri/Atanpi/F64/IN/TMD.lean#L58) |
| **[`atanpif`](docs/atanpif.md)** | 49.7ᵖ / 6.0ᵖ | 50.6 / 7.7 | 50.6 / 7.7 | 69.2 / 10.5 | ([`atanpif_cell`](Mathri/Atanpi/F32/CR/TMD.lean#L193)) |
| **[`cbrt`](docs/cbrt.md)** | 49.6ᵃ / 6.1ᵃ | 42.2 / 8.9 | 36.8 / 6.0 | 42.6 / 12.2 | — |
| **[`cbrtf`](docs/cbrtf.md)** | 40.7ᶜ / 6.1ᵐ | 41.0 / 6.0 | 41.0 / 6.0 | 43.8 / 9.0 | — |
| **[`compoundn`](docs/compoundn.md)** | — | 62.5 / 21.8 | 49.8 / 17.0 | 71.7 / 23.7 | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L84), [`pow_in_tmd`](Mathri/Pow/F64/IN/TMD.lean#L49),<br>[`compoundn_over_tmd`](Mathri/Compoundn/F64/CR/TMD.lean#L33)<br>(`1 + x` exact, `n` in [-180,13113]) |
| **[`compoundnf`](docs/compoundn.md)** | — | 37.6 / 16.2 | 38.2 / 11.4 | 46.0 / 17.8 | — |
| **[`cos`](docs/cos.md)** | 61.0ᶜᵖ / 13.0ᶜ | 46.1 / 10.0 | 38.7 / 6.5 | 62.9 / 12.0 | [`cos_tmd`](Mathri/Cos/F64/CR/TMD.lean#L43) |
| **[`cosf`](docs/cosf.md)** | 42.2ᶜ / 10.0ᶜ | 38.9 / 9.0 | 35.0 / 5.0 | 68.4 / 11.2 | ([`cosf_tmd`](Mathri/Cos/F32/CR/TMD.lean#L98), [`cosf_cell`](Mathri/Cos/F32/CR/CellPoly/TMD.lean#L343)) |
| **[`cosh`](docs/sinh.md)** | 54.4ᵖ / 14.5ᵃ | 40.8 / 8.7 | 49.1 / 7.2 | 51.8 / 12.4 | [`cosh_tmd`](Mathri/Sinh/F64/CR/TMD.lean#L40) |
| **[`coshf`](docs/sinhf.md)** | 37.5ᵃ / 7.5ᵃ | 33.2 / 5.2 | 29.3 / 5.1 | 61.2 / 9.3 | ([`coshf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L96), [`coshf_cell`](Mathri/Sinh/F32/CR/CellPoly/TMD.lean#L115)) |
| **[`cospi`](docs/pi.md)** | 47.0ᵃ / 10.9ᵖ | 42.9 / 8.6 | 40.9 / 7.2 | 48.7 / 13.6 | [`sinpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L59), [`cospi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L62), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L74) |
| **[`cospif`](docs/pif.md)** | 41.1ᶜ / 6.1ᶜ | 37.0 / 8.7 | 30.1 / 5.0 | 67.4 / 10.2 | ([`cospif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L120), [`cospif_cell`](Mathri/Pi/F32/CR/CellPoly/TMD.lean#L596)) |
| **[`erf`](docs/erf.md)** | 71.2ᵍ / 18.4ᶜ | 53.1 / 17.9 | 50.5 / 13.0 | 57.5 / 19.9 | [`erf_tmd`](Mathri/Erf/F64/CR/TMD.lean#L47) |
| **[`erfc`](docs/erfc.md)** | 72.8ᵍ / 31.4ᵖ | 50.5 / 16.7 | 46.7 / 11.9 | 55.6 / 20.2 | [`erfc_tmd`](Mathri/Erfc/F64/CR/TMD.lean#L52) |
| **[`erfcf`](docs/erfcf.md)** | 63.7ᴹ / 12.8ᵖ | 38.6 / 8.4 | 38.6 / 8.4 | 53.0 / 10.8 | ([`erfcf_cell`](Mathri/Erfc/F32/CR/TMD.lean#L85)) |
| **[`erff`](docs/erff.md)** | 49.0ᵖ / 5.0ᵖ | 38.5 / 8.5 | 38.5 / 8.5 | 50.7 / 10.0 | ([`erff_cell`](Mathri/Erf/F32/CR/TMD.lean#L52)) |
| **[`exp`](docs/exp.md)** | 35.1ᵍ / 5.5ᵍ | 31.2 / 8.7 | 29.1 / 5.0 | 48.4 / 10.6 | [`exp_tmd`](Mathri/Exp/F64/CR/TMD.lean#L42) |
| **[`exp10`](docs/exp10.md)** | 36.1ᵍ / 5.3ᵍ | 32.0 / 8.7 | 32.9 / 5.0 | 48.7 / 10.0 | [`exp10_tmd`](Mathri/Exp10/F64/CR/TMD.lean#L46) |
| **[`exp10f`](docs/exp10f.md)** | 37.7ᵍ / 4.0ᵃ | 33.7 / 5.1 | 36.5 / 5.0 | 55.1 / 7.3 | [`exp10f_cell`](Mathri/Exp10/F32/CR/TMD.lean#L103) |
| **[`exp10m1`](docs/exp10m1.md)** | 53.7ᵖ / 10.8ᵖ | 46.7 / 10.9 | 41.7 / 6.4 | 53.3 / 12.7 | [`exp10m1_tmd`](Mathri/Exp10m1/F64/CR/TMD.lean#L45) |
| **[`exp10m1f`](docs/exp10m1f.md)** | 39.4ᴹᵖ / 8.1ᴹ | 35.8 / 5.7 | 38.6 / 5.0 | 53.4 / 8.2 | [`exp10m1f_cell`](Mathri/Exp10m1/F32/CR/TMD.lean#L78) |
| **[`exp2`](docs/exp2.md)** | 31.8ᵐ / 5.0ᵍᵐ | 29.2 / 6.8 | 28.3 / 5.0 | 35.1 / 8.5 | [`exp2_tmd`](Mathri/Exp2/F64/CR/TMD.lean#L42) |
| **[`exp2f`](docs/exp2f.md)** | 30.5ᶜ / 4.0ᵃᵍᵐ | 33.6 / 5.1 | 34.3 / 4.0 | 50.6 / 9.0 | ([`exp2f_cell`](Mathri/Exp2/F32/CR/TMD.lean#L87)) |
| **[`exp2m1`](docs/exp2m1.md)** | 55.5ᵖ / 11.8ᵖ | 49.3 / 13.9 | 41.1 / 6.4 | 56.5 / 15.7 | [`exp2m1_tmd`](Mathri/Exp2m1/F64/CR/TMD.lean#L46) |
| **[`exp2m1f`](docs/exp2m1f.md)** | 36.2ᵖ / 6.5ᵖ | 34.6 / 5.2 | 37.7 / 5.0 | 52.4 / 8.2 | [`exp2m1f_cell`](Mathri/Exp2m1/F32/CR/TMD.lean#L223) |
| **[`expf`](docs/expf.md)** | 34.7ᵃ / 4.0ᵃ | 34.5 / 5.0 | 36.6 / 5.0 | 55.3 / 9.5 | ([`expf_cell`](Mathri/Exp/F32/CR/TMD.lean#L127)) |
| **[`expm1`](docs/expm1.md)** | 51.8ˢ / 13.7ᵖ | 34.8 / 8.0 | 41.5 / 6.2 | 55.2 / 14.3 | [`expm1_tmd`](Mathri/Expm1/F64/CR/TMD.lean#L45) |
| **[`expm1f`](docs/expm1f.md)** | 39.8ᴹ / 8.0ᵖ | 35.0 / 5.1 | 38.9 / 5.0 | 53.2 / 8.2 | [`expm1f_cell`](Mathri/Expm1/F32/CR/TMD.lean#L145) |
| **[`hypot`](docs/hypot.md)** | 43.3ᵃ / 4.7ᵃ | 35.9 / 8.1 | 31.4 / 5.3 | 42.4 / 9.8 | — |
| **[`hypotf`](docs/hypotf.md)** | 28.0ᵍ / 3.0ᵃ | 28.0 / 4.0 | 28.0 / 4.0 | 50.9 / 8.4 | — |
| **[`lgamma`](docs/lgamma.md)** | 126ᵍ / 52.5ᶜ | 84.2 / 32.4 | 80.0 / 27.9 | 86.8 / 35.9 | [`lgamma_tmd`](Mathri/Lgamma/F64/CR/TMD.lean#L57) |
| **[`lgammaf`](docs/lgamma.md)** | 81.2ᴹ / 32.9ᴹ | 55.5 / 14.4 | 55.5 / 14.4 | 70.3 / 18.0 | ([`lgammaf_cell`](Mathri/Lgamma/F32/CR/TMD.lean#L1057)) |
| **[`log`](docs/log.md)** | 41.9ᵖ / 7.6ᵖ | 40.2 / 8.1 | 40.1 / 6.5 | 47.5 / 10.2 | [`log_tmd`](Mathri/Log/F64/CR/TMD.lean#L39) |
| **[`log10`](docs/log10.md)** | 45.7ᵖ / 8.7ᵖ | 43.2 / 8.7 | 41.7 / 7.0 | 49.0 / 11.3 | [`log10_tmd`](Mathri/Log10/F64/CR/TMD.lean#L51) |
| **[`log10f`](docs/log10f.md)** | 36.0ᶜ / 5.0ᵃ | 36.6 / 5.1 | 36.6 / 5.1 | 53.7 / 8.5 | [`log10f_cell`](Mathri/Log10/F32/CR/TMD.lean#L146) |
| **[`log10p1`](docs/log10p1.md)** | 60.2ᵖ / 17.6ᵖ | 48.8 / 11.7 | 48.3 / 9.1 | 52.5 / 13.4 | [`log10p1_tmd`](Mathri/Log10p1/F64/CR/TMD.lean#L55) |
| **[`log10p1f`](docs/log10p1f.md)** | 40.5ᶜ / 7.2ᵖ | 40.4 / 5.6 | 40.4 / 5.6 | 59.4 / 9.0 | [`log10p1f_cell`](Mathri/Log10p1/F32/CR/TMD.lean#L461) |
| **[`log1p`/`logp1`](docs/log1p.md)** | 52.8ˢ / 13.3ᶜ | 43.4 / 10.6 | 43.4 / 8.5 | 50.5 / 12.3 | [`log1p_tmd`](Mathri/Log1p/F64/CR/TMD.lean#L46), [`log1p_tmd_small`](Mathri/Log1p/F64/CR/TMD.lean#L59) |
| **[`log1pf`/`logp1f`](docs/log1pf.md)** | 40.9ᵃ / 7.0ᵃ | 40.3 / 5.5 | 40.3 / 5.5 | 59.5 / 10.3 | [`log1pf_cell`](Mathri/Log1p/F32/CR/TMD.lean#L253) |
| **[`log2`](docs/log2.md)** | 43.6ᵖ / 7.3ᵖ | 43.0 / 8.7 | 42.0 / 7.0 | 49.0 / 11.3 | [`log2_tmd`](Mathri/Log2/F64/CR/TMD.lean#L40) |
| **[`log2f`](docs/log2f.md)** | 34.7ᶜ / 5.0ᵃᵐᵖ | 36.6 / 5.0 | 36.6 / 5.0 | 53.2 / 8.2 | ([`log2f_cell`](Mathri/Log2/F32/CR/CellPoly/TMD.lean#L255)) |
| **[`log2p1`](docs/log2p1.md)** | 59.8ᵖ / 18.6ᵖ | 48.9 / 11.8 | 48.1 / 9.0 | 52.2 / 13.2 | [`log2p1_tmd`](Mathri/Log2p1/F64/CR/TMD.lean#L44) |
| **[`log2p1f`](docs/log2p1f.md)** | 40.4ᶜ / 7.2ᵖ | 39.8 / 5.4 | 39.8 / 5.4 | 59.1 / 8.8 | [`log2p1f_cell`](Mathri/Log2p1/F32/CR/TMD.lean#L687) |
| **[`logf`](docs/logf.md)** | 34.8ᵃ / 5.0ᵐ | 36.6 / 5.1 | 36.6 / 5.1 | 53.6 / 8.2 | ([`logf_cell`](Mathri/Log/F32/CR/CellPoly/TMD.lean#L144)) |
| **[`pow`](docs/pow.md)** | 79.8ᵍ / 14.8ᵍ | 63.9 / 15.2 | 66.3 / 13.7 | 70.7 / 18.9 | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L84) (`y` in [-180,13113] ∩ ℤ),<br>[`pown_tmd`](Mathri/Pow/F64/CR/TMD.lean#L90) (\|`y`\| > 2^53) |
| **[`powf`](docs/powf.md)** | 65.5ᵍ / 8.9ᵃ | 72.1 / 11.2 | 71.9 / 10.0 | 75.3 / 12.7 | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L73) |
| **[`pown`](docs/pow.md)** | 23.8ˢ / 27.2ˢ | 42.6 / 16.7 | 66.4 / 13.6 | 57.3 / 19.6 | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L84) (`n` in [-180,13113]),<br>[`pown_tmd`](Mathri/Pow/F64/CR/TMD.lean#L90) (\|`n`\| > 2^53) |
| **[`powr`](docs/pow.md)** | — | 63.9 / 15.3 | 66.1 / 13.5 | 70.7 / 18.8 | [`pow_tmd`](Mathri/Pow/F64/CR/TMD.lean#L84) (`y` in [-180,13113] ∩ ℤ),<br>[`pown_tmd`](Mathri/Pow/F64/CR/TMD.lean#L90) (\|`y`\| > 2^53) |
| **[`pownf`](docs/powf.md)** | 63.6ᵏ / 30.8ᵏ | 73.4 / 10.6 | 72.3 / 9.0 | 47.5 / 14.4 | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L73), [`pownf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L84) |
| **[`powrf`](docs/powf.md)** | — | 70.3 / 10.4 | 69.9 / 8.7 | 75.4 / 12.8 | [`powf_tmd`](Mathri/Pow/F32/CR/TMD.lean#L73) |
| **[`rootn`](docs/rootn.md)** | — | 68.8 / 17.0 | 66.8 / 13.1 | 72.5 / 21.1 | — (`n` in [-4,4]) |
| **[`rootnf`](docs/rootn.md)** | — | 65.2 / 11.1 | 64.1 / 9.0 | 67.1 / 14.4 | [`rootnf_tmd`](Mathri/Rootn/F32/CR/TMD.lean#L43), [`rootnf_in_tmd`](Mathri/Rootn/F32/IN/TMD.lean#L41) |
| **[`rsqrt`](docs/rsqrt.md)** | 38.0ᶜ / 5.1ᶜ | 33.2 / 5.4 | 33.2 / 5.4 | 61.3 / 8.7 | — |
| **[`rsqrtf`](docs/rsqrtf.md)** | 29.0ᴹ / 4.0ᴸ | 29.0 / 4.0 | 29.0 / 4.0 | 31.4 / 6.4 | — |
| **[`sin`](docs/sin.md)** | 60.9ᶜ / 12.8ᶜ | 44.9 / 10.0 | 38.5 / 6.5 | 61.4 / 11.9 | [`sin_tmd`](Mathri/Sin/F64/CR/TMD.lean#L43) |
| **[`sinf`](docs/sinf.md)** | 42.4ᶜ / 7.4ᶜ | 38.5 / 9.0 | 35.0 / 5.0 | 67.0 / 11.1 | ([`sinf_tmd`](Mathri/Sin/F32/CR/TMD.lean#L95), [`sinf_cell`](Mathri/Sin/F32/CR/CellPoly/TMD.lean#L320)) |
| **[`sinh`](docs/sinh.md)** | 57.9ᵃᵖ / 14.8ᵃ | 43.6 / 11.1 | 47.5 / 8.4 | 59.3 / 18.6 | [`sinh_tmd`](Mathri/Sinh/F64/CR/SinhTMD.lean#L40) |
| **[`sinhf`](docs/sinhf.md)** | 40.7ᵃ / 9.3ᴸ | 33.2 / 5.2 | 33.2 / 5.2 | 61.1 / 9.2 | ([`sinhf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L91), [`sinhf_cell`](Mathri/Sinh/F32/CR/CellPoly/TMD.lean#L78)) |
| **[`sinpi`](docs/pi.md)** | 46.3ᵃ / 11.0ᵖ | 40.9 / 8.6 | 40.8 / 7.0 | 47.1 / 14.4 | [`sinpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L59), [`cospi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L62), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L74) |
| **[`sinpif`](docs/pif.md)** | 42.0ᵖ / 7.0ᵖ | 38.0 / 8.8 | 30.7 / 5.0 | 52.7 / 9.1 | ([`sinpif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L115), [`sinpif_cell`](Mathri/Pi/F32/CR/CellPoly/TMD.lean#L592)) |
| **[`tan`](docs/tan.md)** | 66.6ᵖ / 13.4ᵖ | 54.8 / 17.5 | 53.7 / 14.0 | 61.8 / 17.6 | [`tan_tmd`](Mathri/Tan/F64/CR/TMD.lean#L55) |
| **[`tanf`](docs/tanf.md)** | 48.1ᵖ / 7.0ᵖ | 43.7 / 7.0 | 43.7 / 7.0 | 79.2 / 14.2 | ([`tanf_tmd`](Mathri/Tan/F32/CR/TMD.lean#L128), [`tanf_cell`](Mathri/Tan/F32/CR/CellPoly/TMD.lean#L473)) |
| **[`tanh`](docs/sinh.md)** | 55.8ᵃ / 12.6ᵃ | 60.2 / 11.9 | 57.7 / 8.0 | 72.5 / 16.2 | [`tanh_tmd`](Mathri/Sinh/F64/CR/TanhTMD.lean#L44) |
| **[`tanhf`](docs/sinhf.md)** | 40.7ᶜ / 6.2ᵖ | 40.6 / 6.7 | 40.6 / 6.7 | 95.2 / 13.6 | ([`tanhf_tmd`](Mathri/Sinh/F32/CR/TMD.lean#L101), [`tanhf_cell`](Mathri/Sinh/F32/CR/CellPoly/TMD.lean#L148)) |
| **[`tanpi`](docs/pi.md)** | 55.3ᵃ / 13.2ᵖ | 50.6 / 14.6 | 49.7 / 11.9 | 62.8 / 20.6 | [`tanpi_tmd`](Mathri/Pi/F64/CR/TMD.lean#L65), [`pix_tmd`](Mathri/Pi/F64/CR/TMD.lean#L74) |
| **[`tanpif`](docs/pif.md)** | 42.9ᶜ / 8.0ᵖ | 42.4 / 6.5 | 39.2 / 5.0 | 60.6 / 10.1 | ([`tanpif_tmd`](Mathri/Pi/F32/CR/TMD.lean#L125), [`tanpif_cell`](Mathri/Pi/F32/CR/CellPoly/TMD.lean#L600)) |
| **[`tgamma`](docs/tgamma.md)** | 74.5ᵏ / 46.2ᵖ | 70.4 / 20.6 | 63.3 / 15.2 | 72.7 / 22.7 | [`tgamma_tmd`](Mathri/Tgamma/F64/CR/TMD.lean#L56) |
| **[`tgammaf`](docs/tgamma.md)** | 62.7ᶜ / 32.3ᵖ | 51.3 / 14.7 | 51.3 / 14.7 | 134 / 48.7 | ([`tgammaf_cell`](Mathri/Tgamma/F32/CR/TMD.lean#L191)) |

Here each timing reads **latency / (reciprocal) throughput** in core cycles of an Apple M4: latency per call with each input depending on the previous result, throughput per element. The inputs are typical ones (e.g. `|y| ≤ 4` for the powers); [docs/timings.md](docs/timings.md) says how and on what they were measured, with the versions of the libraries. **Best libm** is the best of nine libraries, for latency and for throughput separately, each marked by the library it comes from: ᵃ Apple's libm (macOS), ᶜ [CORE-MATH](https://core-math.gitlabpages.inria.fr/), ᵍ glibc, ᴸ [LLVM-libc](https://libc.llvm.org/), ᵐ [musl](https://musl.libc.org/), ˢ [GSL](https://www.gnu.org/software/gsl/), ᵏ [Cephes](https://www.netlib.org/cephes/), ᴹ [Metallic](https://github.com/jdh8/metallic-rs) and ᵖ [pxfm](https://github.com/awxkee/pxfm), several marks when they tie to the digits shown. Every library's own timings, in every rounding mode and also on inputs of every magnitude, and more timings and detailed notes are on the page linked from the function's name; [docs/timings/](docs/timings.md#the-files) has all of them in files.

Each program comes with a Lean theorem (named in `mathri.h`) stating its error bound in ulps of the exact result. Normally Lean's standard three axioms (`propext`, `Classical.choice`, `Quot.sound`) are enough, but `_cr` functions are prone to the [table-maker's dilemma](https://en.wikipedia.org/wiki/Rounding#Table-maker's_dilemma) (TMD) so they require additional TMD axioms, mostly adopted from CORE-MATH's lists of hard-to-round inputs. In order to save the checking time, binary32 functions also require TMD "axioms" which are separately proven from the optional target `MathriTMD` ([`MathriTMD.lean`](MathriTMD.lean)); they are denoted in parentheses. Where no search of hard-to-round inputs exists, there is no axiom either: a `_cr` function may then find that it cannot round its result, and reports the call on stderr and exits instead of returning (no input is known to do so). The theorem says that a run that returns is correctly rounded, and that no run fails where the axiom applies, which the table gives after its name.

### Complex functions

`mathri_complex.h` declares the complex versions of the functions in the table above by their ISO C names (`mathri_cexpf_pe0`, `mathri_csqrt_pe2`, …), those C23 only reserves (`cexp2`, `clog1p`, `csinpi`, …) included. Their suffixes say how the error is measured: with `_peN` the real and the imaginary part are each within 2<sup>N</sup> ulp of the part of the exact value *v*, in ulps of that part, as in [GNU MPC](https://www.multiprecision.org/); with `_pnN` each is within 2<sup>N</sup> ulp(|*v*|), and with `_pnNk` that bound grows with the condition of the function. Each function has one kind. The complex functions have no `_cr`, `_in` or vector versions. [docs/complex.md](docs/complex.md) lists the functions, their accuracy and the ones that are missing. `abi/exports.txt` does not cover their names yet.

### Special functions

`mathri_special.h`, which includes `mathri.h`, declares functions beyond the elementary ones, most of them not in ISO C, by their usual names: the error function's relatives (`erfcx`, `erfinv`, `dawson`, …), the normal distribution (`ndtr`, `ndtri`, `npdf`, …), activation functions and their kin (`gelu`, `silu`, `logistic`, `softmax2`, …), elliptic, exponential and Fresnel integrals, Bessel functions, trigonometric functions in degrees, reciprocal ones (`sec`, `coth`, …) and forms that avoid cancellation or overflow (`cosm1`, `exprel`, `sinc`, `log1pexp`, …). Their suffixes and promises are those above, but not every function has both formats, `_cr` and `_in` exist for some of the binary32 ones only, and in binary64 the least `_pN` may be above `_p0`. [docs/special.md](docs/special.md) lists the functions, their accuracy and the axioms they assume.

## Building

The C sources in [`c/`](c/) are generated from the proofs and committed, so Lean is not needed to use them:

```sh
make -C c -j                         # c/build/libmathri.a, with -O3 -march=native by default
make -C c -j CFLAGS='-O2 -mfma'      # or your own flags; the required ones below are always added
```

Link `c/build/libmathri.a` and include `c/mathri.h` (or `c/mathri_special.h`, `c/mathri_complex.h`); the build prints `MATHRI_FMA` (below). Any other build system can do the same: compile every `.c` file under `c/`, preferably into a static library so that only the functions in use get linked. The C is C99 with GNU C vector extensions (GCC or Clang) and no dependencies, not even libm. `mathri.h` can be read from C++ as well, and by other compilers (MSVC) for the scalar functions alone. The proofs rely on IEEE 754 binary32 and binary64 semantics, so it has to be compiled with:

* `-ffp-contract=off`, and no `-ffast-math`,
* `FLT_EVAL_METHOD == 0`.

The C refuses to compile when it can detect a violation.

**Enable FMA whenever possible, e.g. `-mfma` on x86-64.** It is essential for the performance and alternative implementations are significantly slower. `c/Makefile` already does so with its default flags; this only matters for your own flags or build system. FMA is used when the target has one (`__FMA__` or `__ARM_FEATURE_FMA`, e.g. `-mfma` on x86-64) and `MATHRI_NO_FMA` is not defined; `MATHRI_FMA` tells which way it went. Each function checks the rounding mode on entry, which costs about one cycle; `-DMATHRI_RM_GUARD=0` drops the check for callers that never leave round-to-nearest. A few correctly rounded functions are not proved for every input, and abort with a message on an input harder to round than their proofs allow: `mathri_atan2_cr`, `mathri_pow_cr`, `mathri_powr_cr` and `mathri_pown_cr` unless the exponent is an integer from -180 to 13113, `mathri_rootn_cr` unless `n` is from -4 to 4, and `mathri_compoundn_cr` outside a few ranges ([docs/compoundn.md](docs/compoundn.md#binary64-_cr-and-_in)). For the powers, `rootn` and `compoundn` this holds in every rounding mode, as for their interval versions (`_in`): a call that returns is correct.

To check the proofs and generate the C again, you need Lean (the version in `lean-toolchain`) with Lake:

```sh
tools/buildpar.py                    # checks every proof within a memory budget (a plain `lake build` may run out)
tools/buildpar.py --root MathriTMD   # optional: proves the axioms in parentheses above (~10 minutes each)
lake build mathri-emit               # the C printer
.lake/build/bin/mathri-emit c        # writes c/
tools/reftab.py                      # downloads the reference tables for the exhaustive tests
tools/check_c.py                     # tests binary32 against MPFR (exhaustively for one argument)
tools/check_c64.py                   # tests binary64 on random and hard-to-round inputs against MPFR
```

Complex and special functions have printers of their own. The special functions call functions and tables that `mathri-emit` prints, so print them again after it:

```sh
lake build Mathri.Complex.Inst Mathri.Complex.Registry
lake env lean --run MathriEmitComplex.lean c
lake build Mathri.Emit.Library Mathri.Registry.Special Mathri.Registry.Tables
lake env lean --run MathriEmitSpecial.lean c
```

The tests compile the C into their own archives under `build/` (with test-only code and `-O2`); link `c/build/libmathri.a` instead.

`mathri-emit` only prints functions whose proofs have been checked, and does not compile if any of them rests on an axiom beyond Lean's three and the TMD axioms. See [`DEVELOPING.md`](DEVELOPING.md) for more.

## Bibliography

- Alexei Sibidanov, Paul Zimmermann and Stéphane Glondu. **The CORE-MATH Project.** 29th IEEE Symposium on Computer Arithmetic (ARITH 2022). <https://core-math.gitlabpages.inria.fr/>. The source of the hard-to-round inputs behind the binary64 TMD axioms, and the reference for the correctly rounded functions.
- Robert Joseph George, Will Adkisson and Anima Anandkumar. **FloatLib: Verified Floating-Point Arithmetic in Lean.** arXiv:2609.19352, 2026. <https://arxiv.org/abs/2609.19352>, <https://github.com/lean-dojo/FloatLib>. The floating-point model that every proof here is stated in.
- Vincent Lefèvre, Tue Ly and Paul Zimmermann. **Computing Hard-to-Round Cases of sin, cos, tan in Double Precision.** 33rd IEEE International Symposium on Computer Arithmetic (ARITH 2026). <https://www.arith2026.org/papers/Computing%20hard-to-round%20cases%20of%20sin_2C%20cos_2C%20tan%20in%20double%20precisio.pdf>. The search for the binary64 hard-to-round cases of `sin`, `cos` and `tan` that the TMD axioms' margin is taken from.

## License

Mathri is a Public Domain ([equivalent](./LICENSE.txt)) software. This software was mostly written by Gemini 4 Neon and Claude Opus 5.5, after multiple false starts (either by hand or by agents).

