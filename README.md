# Heteroclinic 18-cycles in vacuum Bianchi $\mathrm{VI}^{*}_{-1/9}$

Jiaxuan Cao  
School of Space and Earth Sciences, Beihang University

[中文说明](README.zh-CN.md) · [Paper I](Bianchi18.pdf) · [Paper II](Bianchi18-II.pdf) · [SHA-256 checksums](SHA256SUMS.txt)

Four routes close up on the boundary of this cosmological model. Which can an interior solution follow as it approaches the initial singularity?

**Only the advanced route (AC) occurs** if the entire past limit set lies in the network of pure connections studied here. Paper I constructs solutions that follow it. Paper II proves that the construction, together with time translation and sign symmetries, accounts for every such solution. The set of these initial states has Hausdorff dimension three and zero four-dimensional volume.

## Papers and proofs

| Manuscript | Read | LaTeX and full Lean library | Lean entry points | Build record |
| --- | --- | --- | --- | --- |
| I · 28 Dec 2026 | [PDF · 25 pages](Bianchi18.pdf) | [Paper I ZIP](Bianchi18-paper-and-proofs.zip) | [ThreeTheorems](ThreeTheorems.lean) · [LapTime](LapTime.lean) | [311 modules](verification-summary.txt) |
| II · 30 Dec 2026 | [PDF · 16 pages](Bianchi18-II.pdf) | [Paper II ZIP](Bianchi18-II-paper-and-proofs.zip) | [PhaseTwo](PhaseTwo.lean) | [357 modules](verification-summary-II.txt) |

The second archive contains all 311 Lean modules from Paper I plus 46 new modules. Download it to check both stages of the proof. The files at the repository root are entry points for reading and depend on imports in the archives.

## How four routes arise

At each of two Kasner points, the curvature transition **N** and a frame transition **Y** can occur in either order. Write **A** for NY and **C** for YN. The letters in a word give the choices at the first and second forks. The rest of each circuit is fixed.

| Word | First fork | Second fork | Interior stable set |
| --- | --- | --- | --- |
| **AC** · advanced | NY | YN | Entire stable set of the network |
| CC · classic | YN | YN | Empty |
| AA | NY | NY | Empty |
| CA | YN | NY | Empty |

Each row includes both signs of each edge. An actual orbit has a single compatible signed cycle as its limit set.

All four routes give the same formal product of logarithmic transition maps. Starting from the limiting entrance direction, three routes violate nonnegativity at an intermediate step. See Figures 1 and 2 of Paper II for the network and the two exit tests.

## Paper I · Exclusion, realization and a local stable manifold

[Two heteroclinic 18-cycles in vacuum Bianchi $\mathrm{VI}^{*}_{-1/9}$](Bianchi18.pdf) starts from the classic and advanced cycles studied by [Buchner](https://arxiv.org/abs/2503.02684v1).

- [Theorem A](ThreeTheorems.lean#L27) excludes a specified common vertex from any interior past limit set contained in the pure classic network. This rules out every signing of the full classic cycle.
- [Theorem B](ThreeTheorems.lean#L43) realizes a signed advanced cycle and its reflection as exact past limit sets, with ordered visits and diverging gaps.
- [Theorem C](ThreeTheorems.lean#L49) identifies the section data whose successive prescribed returns remain in a small box. They form a two-dimensional $C^1$ graph. Its local flow saturation has codimension one in the interior.

## Paper II · The full stable set

[The full stable set of a heteroclinic 18-cycle network in vacuum Bianchi $\mathrm{VI}^{*}_{-1/9}$](Bianchi18-II.pdf) starts with an arbitrary interior orbit approaching the 22-edge network. No sequence of returns or branch choices is assumed.

- [Theorem A](PhaseTwo.lean#L24) shows that every such orbit meets a sign copy of the section graph. Its images under the flow for all real times give eight disjoint sets of initial states. Two remain in the component with positive y and A.
- [Theorem B](PhaseTwo.lean#L58) identifies all possible full past limit sets as the eight compatible signed AC cycles. Each orbit tracks exactly one. It eventually stays a positive distance from the alternative arcs above any fixed positive amplitude threshold.
- [Theorem C](PhaseTwo.lean#L47) proves dimension three and four-dimensional nullity for each signed stable set, the two branches in the positive component together, and the full union.

The 18 transitions recur in order. The gaps between successive marked visits tend to infinity. For the successive laps selected in Corollary 8.1 of Paper II, the normalized durations satisfy

$$
\lim_{m\to\infty}\frac{T_{m+1}}{T_m}
=\frac{287+17\sqrt{285}}{2}\approx 286.9965.
$$

The hypothesis concerns **all** past accumulation points. The results leave open the behaviour of solutions whose limit sets extend beyond this pure network.

## Reproduction

From the directory containing both downloaded archives, run each quick check in its own extracted folder. Both use Python 3.10 or later. Paper I also uses SymPy 1.14.0.

```sh
unzip Bianchi18-paper-and-proofs.zip
(cd Bianchi18 && python3 -B check_manuscript.py)

unzip Bianchi18-II-paper-and-proofs.zip
(cd Bianchi18-II && python3 -B review/geometry_exact.py && python3 -B review/manuscript.py)
```

These checks cover the finite calculations and manuscript data. For a fresh Lean build, axiom audit and kernel replay, use Lean 4.37.1 and Mathlib v4.37.1. Follow `verification/README.md` in the first archive or `verification/verify/README.md` in the second. The README in each archive also explains how to rebuild its PDF. For theorem names, see Appendix A of Paper I and Section 10 of Paper II.

## Research status and AI use

Both manuscripts await peer review. Under the author's direction, OpenAI Codex agents developed arguments and Lean proofs, searched the literature, performed checks and drafted the texts. Each paper includes a *Use of AI* statement. Formal verification starts from the stated constrained equations. The physical derivation and literature comparison require separate assessment. Kernel replay is relative to the imported dependencies.
