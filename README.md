# Heteroclinic cycles in vacuum Bianchi $\mathrm{VI}^{*}_{-1/9}$

Jiaxuan Cao  
School of Space and Earth Sciences, Beihang University

[中文说明](README.zh-CN.md) · [Paper I](Bianchi18.pdf) · [Paper II](Bianchi18-II.pdf) · [Paper III](Bianchi18-III.pdf) · [SHA-256 checksums](SHA256SUMS.txt)

The boundary of this cosmological model admits four pure routes around the same pair of forks. Which can an interior solution follow on its way to the initial singularity?

**Only the advanced route (AC) occurs when the entire past limit set lies in the specified network.** Paper I constructs solutions that follow an 18-cycle. Paper II finds every initial state that approaches the pure network. Paper III adds direct mixed connections at both forks and proves that the stable set stays the same. It also gives examples of **every even length from 16 onwards**.

## Papers and proofs

| Manuscript | Read | LaTeX and full Lean library | Lean entry points | Build record |
| --- | --- | --- | --- | --- |
| I · 28 Dec 2026 | [PDF · 25 pages](Bianchi18.pdf) | [Paper I ZIP](Bianchi18-paper-and-proofs.zip) | [ThreeTheorems](ThreeTheorems.lean) · [LapTime](LapTime.lean) | [311 modules](verification-summary.txt) |
| II · 30 Dec 2026 | [PDF · 16 pages](Bianchi18-II.pdf) | [Paper II ZIP](Bianchi18-II-paper-and-proofs.zip) | [PhaseTwo](PhaseTwo.lean) | [357 modules](verification-summary-II.txt) |
| III · 31 Dec 2026 | [PDF · 34 pages](Bianchi18-III.pdf) | [Paper III ZIP](Bianchi18-III-paper-and-proofs.zip) | [PhaseThree](PhaseThree.lean) · [PhaseFour](PhaseFour.lean) · [Article](Article.lean) | [561 modules](verification-summary-III.txt) |

**For the full Lean library, download the Paper III ZIP.** Its 561 modules cover all four stages (311 + 46 + 25 + 179). The Lean files at the repository root are reading copies that depend on imports in the archives. Each ZIP contains the LaTeX source for its own paper.

## The original 18-cycle

At each of two Kasner points, the curvature transition **N** and a frame transition **Y** can occur in either order. Write **A** for NY and **C** for YN. The letters in a word give the choices at the first and second forks. The rest of each circuit is fixed.

| Word | First fork | Second fork | Interior stable set |
| --- | --- | --- | --- |
| **AC** · advanced | NY | YN | Entire stable set of the network |
| CC · classic | YN | YN | Empty |
| AA | NY | NY | Empty |
| CA | YN | NY | Empty |

Each row includes both signs of each edge. An interior orbit approaching the network has a single compatible signed cycle as its past limit set.

All four routes give the same formal product of logarithmic transition maps. Starting from the limiting entrance direction, three routes violate nonnegativity at an intermediate step. See Figures 1 and 2 of Paper II for the network and the two exit tests.

## Paper I · Exclusion, realization and a local stable manifold

[Two heteroclinic 18-cycles in vacuum Bianchi VI* (−1/9)](Bianchi18.pdf) starts from the classic and advanced cycles studied by [Buchner](https://arxiv.org/abs/2503.02684v1).

- [Theorem A](ThreeTheorems.lean#L27) excludes a specified common vertex from any interior past limit set contained in the pure classic network. This rules out every signing of the full classic cycle.
- [Theorem B](ThreeTheorems.lean#L43) realizes a signed advanced cycle and its reflection as exact past limit sets, with ordered visits and diverging gaps.
- [Theorem C](ThreeTheorems.lean#L49) identifies the section data whose successive prescribed returns remain in a small box. They form a two-dimensional $C^1$ graph. Its local flow saturation has codimension one in the interior.

## Paper II · The full stable set

[The full stable set of a heteroclinic 18-cycle network in vacuum Bianchi VI* (−1/9)](Bianchi18-II.pdf) starts with an arbitrary interior orbit approaching the 22-edge network. No sequence of returns or branch choices is assumed.

- [Theorem A](PhaseTwo.lean#L24) shows that every such orbit meets a sign copy of the section graph. Its images under the flow for all real times give eight disjoint sets of initial states. Two remain in the component with positive y and A.
- [Theorem B](PhaseTwo.lean#L58) identifies all possible full past limit sets as the eight compatible signed AC cycles. Each orbit tracks exactly one. It eventually stays a positive distance from the alternative arcs above any fixed positive amplitude threshold.
- [Theorem C](PhaseTwo.lean#L47) proves dimension three and four-dimensional nullity for each signed stable set, the two branches in the positive component together, and the full union.

The 18 transitions recur in order. The gaps between successive marked visits tend to infinity. For the successive laps selected in Corollary 8.1 of Paper II, the normalized durations satisfy

$$
\lim_{m\to\infty}\frac{T_{m+1}}{T_m}
=\frac{287+17\sqrt{285}}{2}\approx 286.9965.
$$

## Paper III · Kasner isolation and cycle selection

[Kasner isolation and cycle selection in exceptional vacuum Bianchi cosmology](Bianchi18-III.pdf) asks what changes when the two transitions at a fork can occur together. Adding all [direct mixed connections](PhaseThree.lean#L27) enlarges the boundary network. It adds no interior initial states to its stable set.

The construction uses a repeating pair of continued-fraction digits $3\le m<n$. The digit shift has period two. Each of the four pure circuits has $L=2(m+n)+2$ transitions. The pair (3, 5) gives the original 18-cycle. Choosing (3, 4) gives 16 transitions, and increasing the second digit by one adds two more.

- **[Theorem A · Selection](Article.lean#L16)**. An interior orbit approaches the enlarged network exactly when the designated Kasner point belongs to its past limit set and is isolated among the Kasner points in that set. Among the 32 compatible signed circuits, precisely the eight AC cycles occur as entire past limit sets of interior orbits in the network.
- **[Theorem B · Geometry](Article.lean#L37)**. For each pair, one embedded three-dimensional $C^1$ patch generates all eight basins by sign changes and rational time shifts. Even the union over all pairs has Hausdorff dimension three and zero four-dimensional volume.
- **[Theorem C · Contact](PhaseThree.lean#L82)**. For (3, 5), if the past limit set of an interior orbit meets the enlarged network, it contains a full signed AC cycle. If the inclusion is strict, the designated vertex is non-isolated among the Kasner limit points. The orbit then makes [repeated excursions](PhaseFour.lean#L25) at least a fixed positive distance away from the enlarged network.

In that last case one can select a sequence of distinct Kasner points on one side of the vertex within the **same past limit set**. Their distances to the vertex satisfy the [spatial scaling law](Article.lean#L59)

$$
\lim_{j\to\infty}\frac{d_{j+1}}{d_j}
=\frac{287-17\sqrt{285}}{2}.
$$

This is the reciprocal of the lap-time factor above. The index orders the selected points by distance. **Whether any interior orbit satisfies this non-isolation hypothesis remains open.**

## Reproduction

Run the commands for the paper of interest from the directory containing the downloaded ZIP. Use Python 3.10 or later. Paper I and the optional identity check for Paper III use SymPy 1.14.0.

```sh
unzip Bianchi18-paper-and-proofs.zip
(cd Bianchi18 && python3 -B check_manuscript.py)

unzip Bianchi18-II-paper-and-proofs.zip
(cd Bianchi18-II && python3 -B review/geometry_exact.py && python3 -B review/manuscript.py)

unzip Bianchi18-III-paper-and-proofs.zip
(cd Bianchi18-III && python3 -B review/manuscript.py)
(cd Bianchi18-III && python3 -B review/identity.py)
```

The quick checks cover manuscript data and finite calculations. To rebuild the proofs, audit the axioms and replay the project modules, use Lean 4.37.1 and Mathlib v4.37.1. Start with the `README.md` inside the relevant ZIP. It also gives the PDF build steps. See Appendix A of Paper I, Section 10 of Paper II and Section 12 of Paper III for the Lean declarations.

The [Paper III verification log](verification-summary-III.txt) separates the clean build of 561 modules from the 49 external examples and the three additional statements in `Article.lean`. These three statements check selected conclusions of Theorems A–C, including the order of their quantifiers.

## Research status and AI use

All three manuscripts are research drafts that have yet to undergo peer review. Under the author's direction, OpenAI Codex agents developed arguments and Lean proofs, searched the literature, performed checks and drafted the texts. Each paper includes a *Use of AI* statement. Formal verification starts from the stated constrained equations. The physical derivation and literature comparison require separate assessment. Kernel replay is relative to the imported dependencies.
