# Third-Party Notices and Attributions

This distribution includes or references third-party materials that retain their own licenses and copyright notices. Nothing in the project's software license (Apache 2.0) or manuscript terms alters the license of any third-party component.

## Locally served font software

- **Raleway Regular** (version `3.000g`, file `assets/raleway-regular.woff2`)
  - Copyright: Copyright (c) 2010 - 2013, Matt McInerney (matt@pixelspread.com), Pablo Impallari (impallari@gmail.com), Rodrigo Fuenzalida (hello@rfuenzalida.com), with Reserved Font Name "Raleway".
  - License: SIL Open Font License 1.1 (`OFL-1.1`) — [`licenses/raleway-ofl-1.1.txt`](licenses/raleway-ofl-1.1.txt)
  - Note: Under OFL-1.1, the font software remains under SIL OFL 1.1 and may not be sold by itself or distributed under another license; the Reserved Font Name "Raleway" applies to modified versions.

- **STIX Two Math Regular** (version `2.13 b171`, file `assets/STIXTwoMath-Regular.woff2`)
  - Copyright: Copyright 2001-2021 The STIX Fonts Project Authors (https://github.com/stipub/stixfonts), with Reserved Font Name "TM Math". STIX Fonts™ is a trademark of The Institute of Electrical and Electronics Engineers, Inc.
  - License: SIL Open Font License 1.1 (`OFL-1.1`) — [`licenses/stix-two-math-ofl-1.1.txt`](licenses/stix-two-math-ofl-1.1.txt)
  - Note: The font is the unmodified upstream file, so the Reserved Font Name is not affected. Under OFL-1.1 it may not be sold by itself or distributed under another license. The verbatim license travels with the font as `stix-two-math-ofl-1.1.txt`.

## Site photography and visual assets

- `assets/portrait.jpg`, `assets/waterfall.jpg`, and site social preview cards (`assets/social-preview*.png`) are visual site assets excluded from the Apache 2.0 software license. They retain their respective rights and are not relicensed for general third-party redistribution.

## Upstream Lean 4 ecosystem dependencies

The formalization builds on Lean 4, mathlib4, and the upstream Lean libraries listed below. Upstream license texts are preserved verbatim.

| Project | Upstream repository | Revision | License | Scope & local compatibility patches |
| :--- | :--- | :--- | :--- | :--- |
| Lean 4 | [leanprover/lean4](https://github.com/leanprover/lean4) | `v4.37.1` | [Apache-2.0](licenses/lean-license.txt) | Downloaded at build time (not bundled in site or archive). |
| mathlib4 | [leanprover-community/mathlib4](https://github.com/leanprover-community/mathlib4) | `58f6e1abecd1` | [Apache-2.0](licenses/mathlib-license.txt) | Downloaded at build time (not bundled in site or archive). |
| Statlib | [stat-lib/statlib](https://github.com/stat-lib/statlib) | `eb94d65b4bbe` | [Apache-2.0](licenses/statlib-license.txt) | Upstream revision materialized and patched for Lean v4.37.1 compatibility. Modified for Lean v4.37.1 compatibility (5 file(s): `Statlib/EValues/Utility/Log.lean`, `Statlib/ForMathlib/Probability/Distributions/Bernoulli.lean`, `Statlib/Inference/QMD.lean`, `lakefile.toml`, `lean-toolchain`). |
| Stat-Lean | [StatLean/Stat-Lean](https://github.com/StatLean/Stat-Lean) | `9d93ce137e52` | [Apache-2.0](licenses/statlean-license.txt) | Upstream revision materialized and patched for Lean v4.37.1 compatibility. Modified for Lean v4.37.1 compatibility (6 file(s): `lakefile.lean`, `lean-toolchain`, `StatLean/AsymptoticStatistics/ForMathlib/Contiguity.lean`, `StatLean/HypothesisTesting/ForMathlib/QuantileFunction.lean`, `StatLean/TimeSeries/ForMathlib/Probability/MartingaleCLT/BrownCLT.lean`, `StatLean/TimeSeries/ForMathlib/Probability/MartingaleCLT/CondCharFun.lean`). |
| FormalSLT | [Robby955/FormalSLT](https://github.com/Robby955/FormalSLT) | `6299afae8cbb` | [MIT](licenses/formalslt-license.txt) | Upstream revision materialized and patched for Lean v4.37.1 compatibility. Modified for Lean v4.37.1 compatibility (2 file(s): `lakefile.lean`, `lean-toolchain`). |
| BrownianMotion | [RemyDegenne/brownian-motion](https://github.com/RemyDegenne/brownian-motion) | `8fd8dc52830c` | [Apache-2.0](licenses/brownian-motion-license.txt) | Upstream revision materialized and patched for Lean v4.37.1 compatibility. Modified for Lean v4.37.1 compatibility (2 file(s): `BrownianMotion/Auxiliary/MeasureTheory.lean`, `BrownianMotion/Gaussian/BrownianMotion.lean`). |
| ProbabilityApproximation | [Polarnova/ProbabilityApproximation](https://github.com/Polarnova/ProbabilityApproximation) | `a2fc5bda874d` | [Apache-2.0](licenses/probability-approximation-license.txt) | Upstream revision materialized and patched for Lean v4.37.1 compatibility. Modified for Lean v4.37.1 compatibility (3 file(s): `ProbabilityApproximation/ChenShao/Leaves.lean`, `ProbabilityApproximation/ChenShao/Concentration.lean`, `ProbabilityApproximation/ChenShao/UniformBerryEsseen.lean`). |
| Cutfast | [djalilchafai/cutoff-fastdiff](https://github.com/djalilchafai/cutoff-fastdiff) | `f5eabb300e29` | [Apache-2.0](licenses/cutfast-license.txt) | Upstream revision materialized unchanged for Lean v4.37.1. |

### Modification notice for patched Apache-2.0 dependencies (Apache 2.0 Section 4(b))

Where local compatibility patches adapt an upstream Apache-2.0 library (Statlib, Stat-Lean, BrownianMotion, and ProbabilityApproximation) to Lean v4.37.1, the changes are limited to Lean toolchain/mathlib API compatibility and are listed explicitly in the table above and supplied as separate diff patches in the verification source archive.
