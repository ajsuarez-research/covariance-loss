# Frequentist Calibration of Martingale Posteriors: The Limits of Predictive Smoothing

Adam J. Suarez · December 2026 · v1.0.0

[Paper and downloads](https://research.ajsuarez.com/covariance-loss/) · [Interactive Lean reader v1.0.0](https://research.ajsuarez.com/covariance-loss/v1.0.0/reader/) · [Verification evidence](https://research.ajsuarez.com/covariance-loss/verification/)

The [complete paper](paper/reading.pdf) contains the article and proofs.
The [article](paper/article.pdf) and [supplement](paper/supplement.pdf)
are also available separately. The [offline reader](paper/v1.0.0/offline-lean-reader.zip)
connects each printed result to its Lean statements. Extract the whole ZIP
before opening the reader. [Citations](paper/citations.bib) cover both the
paper and the software.

The author reviewed the full paper. Lean checked the formal proofs against
their statements. Matching the printed claims to those statements requires
separate mathematical judgment. The [verification record](paper/verification/verification-record.json)
reports the scope of both checks. The [replay report](paper/verification/multi-kernel.json)
records the standard Lean verdict and the separate Nanoda outcome. An
inconclusive attempt supplies no Nanoda verdict. Routine CI runs only the
standard replay and verifies the recorded results against the source files.

## Reproduce the checks

Use Pixi on Linux x86-64 or Apple silicon. Start in the root of a clean
checkout. The first check compares the files in the [source download](paper/v1.0.0/covariance-loss-lean-v1.0.0.zip)
with the build inputs, including every library license reference.

~~~sh
pixi install --locked --manifest-path lean/pixi.toml
pixi run --locked --manifest-path lean/pixi.toml python -B scripts/release.py check
~~~

The [Lean instructions](lean/README.md) also work from the extracted
source download. The [numerical supplement](paper/numerical-supplement.zip)
contains its own code and reproduction instructions.

For routine verification and the first edition build, run the following command
in the original checkout before compiling any project modules. It downloads
dependencies, compiles the Lean project cleanly, checks the axiom answers in
order, runs one standard Lean kernel replay on a supported sandbox runner,
verifies the recorded outcomes against the distributed
proof inputs, and writes the
reader ZIP and run evidence in `dist/`. The build needs no previous release
or run.

~~~sh
pixi run --locked --manifest-path lean/pixi.toml python -B scripts/release.py build
~~~

A change to the Lean sources, imports, proof scope, toolchain, dependency
locks, patches or required checkers requires fresh verification. For changes
only to prose, metadata, packaging or correspondence, check that the same
proof inputs still underlie the recorded results.

The [software license](LICENSE), [paper terms](paper/LICENSE-PAPER.txt)
and [third-party notices](paper/THIRD_PARTY_NOTICES.md) identify the
applicable terms for the individual files.
