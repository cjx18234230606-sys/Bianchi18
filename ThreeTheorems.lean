import GeometricClosedVI
import GeometricUnsigned
import AdvancedRatios
import ConeMirror

/-!
# Three theorems for the vacuum VI* (−1/9) flow

Time increases into the past. All limits use the complete flow of VI.field.

* classic: exclusion of a full classic cycle, even with signs mixed.
* advanced: infinite tracking with both sign choices and the full limit sets.
* stable: exact local trapped set on a physical section, dimension two on
  the section and three after local flow saturation, for both signs.

The last two theorems apply to every physical section with
0 < δ ≤ 1/20000. No trajectory, crossing data or remainder estimate
is a hypothesis of any of the three statements.
-/
noncomputable section
open Set Filter VI VI.Signed
open scoped Topology
namespace Bianchi18

/-- Any subset of the pure classic network containing vertex 13 is
excluded as the complete past limit set of an interior solution. -/
theorem classic (q : Space) (hi : Interior q.val)
    {S : Set Space} (sub : S ⊆ classicSpace) (hit : node13 ∈ S) :
    Lift18.alpha (trajectory q) ≠ S := by
  apply classic_exclusion q hi
  · exact (Set.image_mono sub).trans_eq readState_classicSpace
  · exact ⟨node13,hit,rfl⟩

/-- The genuine trajectory cannot come arbitrarily close to vertex 13
at late times if it approaches the whole classic network in distance. -/
theorem classic_gap (q : Space) (hi : Interior q.val)
    (near : Tendsto (fun t => Metric.infDist (trajectory q t) classicSpace) atTop (𝓝 0)) :
    ∃ r > 0, ∃ T : ℝ, ∀ t ≥ T, r ≤ dist (trajectory q t) node13 :=
  classicSpace_eventual_gap q hi near

/-- Both fixes the signed network by explicit coordinates and includes
both exact alpha-set equalities and ordered visits with diverging gaps. -/
theorem advanced {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ 1/20000) :
    ∃ q : Space, Both δ q :=
  advanced_existence hp hs

/-- PhysicalSurface and MirrorSurface include the if-and-only-if
description of the trapped graph and the ranks of its embeddings. -/
theorem stable {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ 1/20000) :
    ∃ r : ℝ, 0 < r ∧ PhysicalSurface δ r ∧ MirrorSurface δ r := by
  obtain ⟨r,hr,h⟩ := advanced_stable hp hs
  exact ⟨r,hr,h,h.reflected⟩

/-- A closed statement with no external parameters. -/
theorem three :
    (∀ q : Space, Interior q.val → ∀ S : Set Space, S ⊆ classicSpace → node13 ∈ S →
      Lift18.alpha (trajectory q) ≠ S) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ 1/20000 → ∃ q : Space, Both δ q) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ 1/20000 → ∃ r : ℝ, 0 < r ∧ PhysicalSurface δ r ∧ MirrorSurface δ r) :=
  ⟨fun q hi _ sub hit => classic q hi sub hit, fun _ => advanced, fun _ => stable⟩

#print axioms classic
#print axioms classic_gap
#print axioms advanced
#print axioms stable
#print axioms three
end Bianchi18
