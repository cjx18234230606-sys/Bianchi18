import MeasureBasin
import AllLaps
import BranchGap
import ClassicEq

/-!
# Full interior stability and selection on the two-fork network

All trajectories are the global VI flow with time increasing towards the past.
AC = NY | YN, CC = YN | YN, AA = NY | NY, CA = YN | NY at the forks.
A word contains both signs of every edge. A ring is one compatible lift.

* complete_stable_set identifies every signed basin and the full union
  as time saturations of one two-dimensional graph.
* zero_measure proves dimension three and four-dimensional nullity.
* classification gives all four outcomes and every possible limit set.

See also B18.order_unique, B18.branch_gap_uniform and B18.universal_laps.
-/
noncomputable section
open Set Filter Topology VI VI.Signed B18 MeasureTheory
namespace Bianchi18

theorem complete_stable_set {δ : ℝ} (hp : 0 < δ) (hs : δ ≤ 1/20000) :
    ∃ R : ℝ, 0 < R ∧ PhysicalSurface δ R ∧ MirrorSurface δ R ∧
      ∃ f : Entry.W₂ → ℝ, let V := physicalSector δ R
      let W := Entry.liftOrbit δ f '' satDomain V
      IsOpen V ∧ V.Nonempty ∧
      (∀ v ∈ V, ContDiffAt ℝ 1 f v ∧ Embedded δ f v ∧
        (∀ θ, Retained (actual δ) weight R (θ,ampLogs δ v) ↔ θ = f v)) ∧
      exactBasin closedChords = W ∧ exactBasin (mirror '' closedChords) = mirror '' W ∧
      (∀ s : Signs, stableSet (ring s) = exactBasin (ring s) ∧
        exactBasin (ring s) = flip s '' W) ∧
      stableSet net = ⋃ s : Signs, flip s '' W ∧
      Pairwise (fun s t : Signs => Disjoint (flip s '' W) (flip t '' W)) ∧
      positiveBasin = W ∪ mirror '' W := by
  obtain ⟨R,hR,h,hm⟩ := stable hp hs
  have hf := h
  obtain ⟨_,f,ho,hn,_,rfl,hg⟩ := hf
  have ht (v) (hv : v ∈ physicalSector δ R) := (hg v hv).2.2.2.2.2.2.2.1
  refine ⟨R,hR,h,hm,f,ho,hn,fun v hv => ⟨(hg v hv).1,(hg v hv).2.2.2.2.2.1,ht v hv⟩,?_⟩
  rw [← physicalFlowSat_eq ht]
  exact ⟨stable_reference hp hs hR h,stable_mirror hp hs hR h,
    fun s => ⟨ring_stable s,signed_full hp hs hR h s⟩,
    net_stable.trans (full_basin hp hs hR h),joint_disjoint h,positive_full hp hs hR h⟩

theorem zero_measure :
    dimH (stableSet net) = 3 ∧ μH[4] (stableSet net) = 0 ∧ ChartNull4 (stableSet net) ∧
    (∀ ν : Measure {q : Space // Interior q.val}, ν ≪ μH[4] →
      ν (Subtype.val ⁻¹' stableSet net) = 0) ∧
    dimH positiveBasin = 3 ∧ μH[4] positiveBasin = 0 ∧ ChartNull4 positiveBasin ∧
    ∀ s : Signs, dimH (stableSet (ring s)) = 3 ∧
      μH[4] (stableSet (ring s)) = 0 ∧ ChartNull4 (stableSet (ring s)) :=
  ⟨net_dimension,net_null,net_chart_null,fun _ => volume_interior,
    positive_dimension,positive_null.1,positive_null.2,
    fun s => ⟨signed_dimension s,signed_null s⟩⟩

theorem classification :
    net = ⋃ a, ⋃ b, eachWord a b ∧
    stableSet (eachWord false false) = stableSet net ∧
    stableSet (eachWord true false) = ∅ ∧
    stableSet (eachWord false true) = ∅ ∧
    stableSet (eachWord true true) = ∅ ∧
    (∀ s : Signs, (exactBasin (ring s)).Nonempty) ∧
    (∀ S : Set Space, S ⊆ net → ((exactBasin S).Nonempty ↔ ∃! s : Signs, S = ring s)) ∧
    (∀ q ∈ stableSet net, ∃! s : Signs, Lift18.alpha (trajectory q) = ring s) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1/20000 → ∀ q : Space,
      (q ∈ stableSet net ↔ ∃! s : Signs, Tracks (flip s ∘ p) (flip s ∘ eAt δ) q) := by
  refine ⟨net_eq_words,?_,?_,?_,?_,realizes,fun _ => all_limits,?_,
    fun _ hp hs _ => order_unique hp hs⟩
  · simpa using metric_four false false
  · simpa using metric_four true false
  · simpa using metric_four false true
  · simpa using metric_four true true
  · rw [net_stable]
    exact fun _ h => decomposition h

theorem no_classic : stableSet VI.classicSpace = ∅ := by
  rw [← B18.classic_eq]
  exact classification.2.2.1

theorem count_lifts :
    Fintype.card Signs = 8 ∧ Function.Injective ring ∧
      Function.Injective (fun a : Bool × Bool => eachWord a.1 a.2) := by
  refine ⟨by decide,fun _ _ he => flip_inj he,?_⟩
  rintro ⟨a,b⟩ ⟨c,d⟩ he
  obtain ⟨rfl,rfl⟩ := eachWord_inj (a:=a) (b:=b) (c:=c) (d:=d) he
  rfl

#print axioms no_classic
#print axioms count_lifts
#print axioms complete_stable_set
#print axioms zero_measure
#print axioms classification
#print axioms B18.branch_gap_uniform
#print axioms B18.universal_laps
end Bianchi18
