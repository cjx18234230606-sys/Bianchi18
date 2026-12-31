import ClassifyMixed3
import Consequences3
import Contact3
import Invariant3

/-!
# Mixed transitions and isolated Kasner rigidity

The flow parameter increases towards the past singularity.
Mixed connections are defined intrinsically by their endpoints in Space.
The stable sets and rigidity statements concern the interior y A ≠ 0.

* mixed_connections identifies both sheets off their coordinate sides
  and classifies all connecting orbits by a unique signed section hit.
* enlarged_network and enlarged_classification give the full stability
  result, including arbitrary intermediate enlargements.
* kasner_isolated_rigidity uses only membership and isolation among
  Kasner limit points at the specified K0.
* contact_dichotomy also covers contact without isolation. Containment
  in the second alternative is strict. No realization of that alternative
  is asserted.
-/
open Set Filter Topology VI VI.Signed B18 MeasureTheory
noncomputable section
namespace Bianchi18

theorem mixed_connections (i : Node) (hi : i = 0 ∨ i = 7) :
    0 < inv3 (pole i) ∧ inv3 (pole i) < 1 ∧
    (∀ z : Space, (z ∈ sheet i ∧ z.val 3 ≠ 0 ∧ z.val 4 ≠ 0) ↔
      Tendsto (trajectory z) atBot (𝓝 (vertex i)) ∧
      Tendsto (trajectory z) atTop (𝓝 (vertex (forkEnd i)))) ∧
    (∀ b c : Bool, Continuous (slice3 i b c)) ∧
    (∀ u : MixedParam i, ∃ z : Space, joins i z ∧ z.val = section3 i u ∧ rad3 z.val = 0) ∧
    (∀ z : Space, joins i z ↔ ∃! a : ℝ × MixedParam i, flow z a.1 = section3 i a.2) := by
  refine ⟨(fork_range3 hi).1,(fork_range3 hi).2,fun _ => mixed_iff_joins hi,
    slice3_cont i,?_,fun _ => joins_iff_unique_slice3 hi⟩
  intro u
  obtain ⟨z,hz,hs,hr⟩ := section3_exists hi u
  exact ⟨z,(mixed_iff_joins hi).mp hz,hs,hr⟩

theorem enlarged_network :
    expanded = net ∪ {z | joins 0 z} ∪ {z | joins 7 z} ∧
    net ⊂ expanded ∧ IsClosed expanded ∧
    (∀ z ∈ expanded, ∀ t : ℝ, trajectory z t ∈ expanded) ∧
    stableSet expanded = stableSet net ∧
    ∀ S : Set Space, net ⊆ S → S ⊆ expanded → stableSet S = stableSet net :=
  ⟨expanded_eq3,expanded_strict3,expanded_closed3,fun _ => expanded_flow,
    expanded_stability3,fun _ => partial_enlargement3⟩

theorem enlarged_classification :
    (∀ S : Set Space, S ⊆ expanded → ((exactBasin S).Nonempty ↔ ∃! s : Signs, S = ring s)) ∧
    exactBasin expanded = ∅ ∧
    (∀ q ∈ stableSet expanded, ∃! s : Signs, Lift18.alpha (trajectory q) = ring s) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ 1/20000 → ∀ q : Space,
      (q ∈ stableSet expanded ↔ ∃! s : Signs, Tracks (flip s ∘ p) (flip s ∘ eAt δ) q)) ∧
    dimH (stableSet expanded) = 3 ∧ μH[4] (stableSet expanded) = 0 ∧
    ChartNull4 (stableSet expanded) ∧
    ∀ ν : Measure {q : Space // Interior q.val}, ν ≪ μH[4] →
      ν (Subtype.val ⁻¹' stableSet expanded) = 0 := by
  rw [expanded_stability3]
  refine ⟨fun _ => expanded_limits3,expanded_not_exact3,?_,
    fun _ hp hs _ => order_unique hp hs,net_dimension,net_null,net_chart_null,
    fun _ => volume_interior⟩
  rw [net_stable]
  exact fun _ => decomposition

theorem kasner_isolated_rigidity {q : Space} (hi : Interior q.val)
    (hk : vertex 0 ∈ Lift18.alpha (trajectory q))
    (h0 : ∃ U ∈ 𝓝 (vertex 0), ∀ z ∈ U, z ∈ Lift18.alpha (trajectory q) →
      z ∈ kas → z = vertex 0) :
    ∃! s : Signs, Lift18.alpha (trajectory q) = ring s := by
  have h := isolated_iff3.mpr ⟨hi,hk,h0⟩
  rw [net_stable] at h
  exact decomposition h

theorem isolated_stable_set :
    {q : Space | Interior q.val ∧ vertex 0 ∈ Lift18.alpha (trajectory q) ∧ IsoZero q} =
    stableSet expanded := by
  rw [expanded_stability3]
  exact Set.ext fun _ => isolated_iff3.symm

theorem contact_dichotomy {q : Space} (hi : Interior q.val)
    (ha : (Lift18.alpha (trajectory q) ∩ expanded).Nonempty) :
    vertex 0 ∈ Lift18.alpha (trajectory q) ∧
    ((IsoZero q ∧ ∃! s : Signs, Lift18.alpha (trajectory q) = ring s) ∨
    (accumulates3 q ∧ ∃ s : Signs, ring s ⊂ Lift18.alpha (trajectory q))) := by
  obtain ⟨s,hs⟩ := contact_ring3 hi ha
  have hk := hs (zero_on_ring s)
  refine ⟨hk,?_⟩
  by_cases h0 : IsoZero q
  · exact Or.inl ⟨h0,kasner_isolated_rigidity hi hk h0⟩
  refine Or.inr ⟨accumulating_iff3.mpr h0,s,hs,?_⟩
  intro hsub
  have h : q ∈ confined net := ⟨hi,hsub.trans (flip_closedChords_net s)⟩
  rw [← net_stable] at h
  exact h0 (net_implies_iso3 h).2.2

#print axioms mixed_connections
#print axioms enlarged_network
#print axioms enlarged_classification
#print axioms kasner_isolated_rigidity
#print axioms isolated_stable_set
#print axioms contact_dichotomy
#print axioms B18.contact_ring3
#print axioms B18.mixed_forces_accumulation3
#print axioms B18.mixed_gap3
#print axioms B18.subnetwork3
end Bianchi18
