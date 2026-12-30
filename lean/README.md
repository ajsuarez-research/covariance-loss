# Frequentist Calibration of Martingale Posteriors: The Limits of Predictive Smoothing

Adam J. Suarez · Lean sources · version 1.0.0

Unpack the source archive in a new directory. From its root on Linux x86-64 or
macOS on Apple silicon, use Pixi and a network connection.

~~~sh
pixi install --locked
pixi run --locked verify-files
pixi run --locked materialize
pixi run --locked check-deps
pixi run --locked cache
pixi run --locked build
pixi run --locked audit
~~~

After installation, verify-files compares the source list and file digests with SHA256SUMS. The next
two obtain the library revisions, apply the supplied patches and check the
results. The cache step is optional. Omit it to compile mathlib locally.

The build runs Lake with the Lean version in lean-toolchain. The final
command repeats AxiomAudit.lean and queries any additional declarations in
the statement mapping. It checks for missing answers and unapproved axioms,
and compares every mapped declaration's axiom list with manifest.json.
The output is in rebuilt/axioms.txt. The approved axioms are propext,
Classical.choice and Quot.sound.

On Linux x86-64 with sandbox support, run one standard replay after the build.

~~~sh
pixi run --locked kernels
~~~

The Lake report is in rebuilt/kernels.json. The separate multi-kernel.json
download records the checks on these proof inputs. In a version 2 report,
read the standard Lean verdict and Nanoda outcome separately. An inconclusive
attempt gives no Nanoda verdict. Version 1 records a historical six-checker run.
Routine verification checks the recorded report and runs only the standard
replay. The standard replay requires a working sandbox.

Use the corresponding reader to compare the printed claims, hypotheses
and definitions with the formal statements. That comparison requires
mathematical judgment. The commands above check the formal sources.
