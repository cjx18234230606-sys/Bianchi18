# Two heteroclinic 18-cycles in vacuum Bianchi $\mathrm{VI}^{*}_{-1/9}$

**Exclusion, realization and a local stable manifold**

Jiaxuan Cao  
School of Space and Earth Sciences, Beihang University

[中文说明](README.zh-CN.md) · [Read the paper (PDF, 25 pages)](Bianchi18.pdf) · [Download the paper, LaTeX and Lean proofs](Bianchi18-paper-and-proofs.zip) · [Verification summary](verification-summary.txt)

Two candidate cycles have the same periodic Kasner parameter and differ in the order of two transitions. Can a single interior orbit follow one of these boundary cycles indefinitely as it approaches the singularity?

## Results

| Theorem | Statement | Lean entry point |
| --- | --- | --- |
| A · Exclusion | An interior orbit whose entire past limit set lies in the pure classic network cannot accumulate at the specified common vertex. This excludes every signing of the full classic cycle. | [Bianchi18.classic](ThreeTheorems.lean) |
| B · Realization | An interior orbit and its reflection have the corresponding signed advanced cycles as their full past limit sets. The visits occur in order, with diverging time gaps. | [Bianchi18.advanced](ThreeTheorems.lean) |
| C · Local geometry | In the prescribed open sector of the physical section, the retained initial data form a two-dimensional $C^1$ graph. Its local flow saturation has codimension one. | [Bianchi18.stable](ThreeTheorems.lean) |

The [lap-time corollary](LapTime.lean) gives a normalized duration limit. Appendix A of the paper maps the mathematical statements to their Lean declarations.

## Reproduction

The two Lean files above are entry points for reading. Their imports and the full development are in the [archive](Bianchi18-paper-and-proofs.zip). After downloading it, run

```sh
unzip Bianchi18-paper-and-proofs.zip
cd Bianchi18
python3 check_manuscript.py
```

The quick check uses Python 3.10 or later and SymPy 1.14.0. It recomputes the table and selected exact constants and checks the sources against the saved records. To rebuild the PDF, follow the enclosed README. For a fresh Lean build, axiom audit and kernel replay, follow `verification/README.md` with Lean and Mathlib 4.37.1.

The recorded checks cover 311 local modules relative to imported dependencies. Formal verification begins with the specified constrained differential equations. Their identification with the physical model and the literature comparison require separate review.

## Research status and disclosure

Research manuscript dated 28 December 2026. It has not been peer reviewed. OpenAI Codex agents developed the arguments and Lean proofs, searched the literature, performed checks and drafted the text under user direction. The manuscript describes this work in its “Use of AI” statement.

[SHA-256 checksums](SHA256SUMS.txt) cover the files in this repository. The archive also contains checksums for its individual files.
