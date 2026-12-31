import A4Corollary
import B4Physical
import B4TransferSharp

/-!
# Phase four — two separate quantifiers

* A4.excursions and A4.metric_law concern the original 18-cycle,
  conditional on non-isolated Kasner contact. The existence of such
  initial data is not part of either statement.
* PhaseFour.uniform covers every pair of natural digits 3 ≤ m < n.
  Size uses the metric on VI.Space. Physical gives a trapped C¹ graph
  for an actual time advance and the exact rational-time representation.
  The times are adaptive samples, not a periodic orbit of the VI flow.
* B4.family_size also controls the union over all digit pairs.
-/
noncomputable section
open Set Filter Topology VI VI.Pure VI.Signed BianchiEra MeasureTheory
open B4 B4.Mid B4.Mid.J4
open B18 (stableSet exactBasin Signs)
namespace PhaseFour

/-- The exceptional case can equivalently be stated only in terms of
the accumulation of Kasner limit points at the distinguished vertex. -/
theorem nonisolated :
    ∃ ε > 0, ∃ R > 0, ∀ q : Space, Interior q.val →
      B18.vertex 0 ∈ Lift18.alpha (trajectory q) → B18.accumulates3 q →
      (∀ T δ : ℝ, 0 < δ → ∃ s > T, ∃ t > s,
        dist (trajectory q s) (B18.vertex 0) < δ ∧
        ε ≤ Metric.infDist (trajectory q t) B18.expanded) ∧
      ∀ r : ℝ, 0 < r → r ≤ R → A4.ScaleLaw q r := by
  obtain ⟨ε,hε,he⟩ := A4.excursions
  obtain ⟨R,hR,hr⟩ := A4.law
  exact ⟨ε,hε,R,hR,fun q hi hk ha => ⟨he q hi hk ha,
    fun r hp hu => hr r hp hu q (A4.exceptional_iff.mpr ⟨hi,hk,ha⟩)⟩⟩

structure Results (m n : ℕ) (u v : ℝ) : Prop where
  digits : Pair m n u v
  period : Function.minimalPeriod shift u = 2 ∧ Function.minimalPeriod shift v = 2
  -- A. Oriented closure, length, distinct poles, and the full set of lifts.
  networks : ∀ a b : Bool,
    B4.Path (base u 1) (block a m ++ block b n) (base u 1) ∧
    (block a m ++ block b n).length = 2*(m+n)+2 ∧
    (net m n u a b ∩ B18.kas).ncard = 2*(m+n)+2 ∧
    ∀ i : ℕ, 0 < i → i < 2*(m+n)+2 →
      run (K u) ((block a m ++ block b n).take i) ≠ K u
  lifts : (Set.range (liftedNet m n u)).ncard = 32
  -- B. Both switches, matrix on the whole plane and the unique physical ray.
  transfer : ∀ x y : ℝ,
    first m n u v x y = (1+slope m n * coef u v)*x + slope m n * (offset u v-1)*y ∧
    second m n u v x y = coef u v*x + offset u v*y
  half : ∀ y : ℝ, E₁ m u (slope m n*y) y = slope n m * (factor u v*y) ∧
      E₂ m u (slope m n*y) y = factor u v*y
  uniqueRay : ∀ x y L : ℝ, 0 ≤ x → 0 < y →
    ((first m n u v x y = L*x ∧ second m n u v x y = L*y) ↔
      x = slope m n*y ∧ L = gain u v)
  -- C. Agreement between the limiting switch tests and actual attraction.
  switches : ∀ a b : Bool,
    (Admits (K u) (block a m ++ block b n) (0,slope m n,1) ↔ a=true ∧ b=false) ∧
    ((stableSet (net m n u a b)).Nonempty ↔ a=true ∧ b=false)
  realizedCount : {S ∈ Set.range (liftedNet m n u) | Realized S}.ncard = 8
  -- D. Existence and graph representation for the physical flow.
  existence : ∀ σ : Signs, Realized (signed m n u σ)
  graph : Physical m n u v
  -- E. Equality, disjointness, dimensions, positive and zero measures.
  classification : ∀ q : Space, q ∈ stableSet (enlarged m n u v) ↔
    Interior q.val ∧ ∃! σ : Signs, Lift18.alpha (trajectory q) = signed m n u σ
  disjoint : Pairwise (fun σ τ : Signs => Disjoint (exactBasin (signed m n u σ))
      (exactBasin (signed m n u τ)))
  size : Size (stableSet (enlarged m n u v))
  components : ∀ σ, Size (exactBasin (signed m n u σ))
  -- F. All mixed connections, invariant basin and isolated-point rigidity.
  mixed : ∀ t ∈ ({u,v} : Set ℝ), ∀ q : Space,
    Mixed.joins (K t) (Mixed.opposite (K t)) q ↔
      ∃! a : ℝ × Mixed.Param (K t), flow q a.1 = Mixed.sectionState (K t) a.2
  extension : total m n u ⊂ enlarged m n u v ∧
    stableSet (net m n u true false) = stableSet (total m n u) ∧
    stableSet (total m n u) = stableSet (enlarged m n u v)
  rigid : ∀ q : Space, q ∈ stableSet (enlarged m n u v) ↔
    Interior q.val ∧ (∃ z ∈ Lift18.alpha (trajectory q), z.val = pole4 (K u)) ∧ Isolated q u

theorem results {m n : ℕ} {u v : ℝ} (h : Pair m n u v) : Results m n u v := by
  refine ⟨h,h.period,fun a b => ⟨h.circuit a b,h.circuit_length a b,h.net_count a b,
    (h.first_return a b).2⟩,h.lifted_count,h.matrix,h.half,fun _ _ _ => h.unique_ray,
    fun a b => ⟨h.admit_cycle a b,h.stable_order a b⟩,h.count,h.realize,h.geometry,
    fun _ => h.full,h.basin_disjoint,h.size,h.signed_size,?_,
    ⟨h.total_ssubset_enlarged,h.stable_equalities⟩,fun _ => h.isolation⟩
  intro t ht q
  have hf : Mixed.Fork (K t) := by
    rcases ht with h'|h'
    · rw [h']
      exact h.forks.1
    · rw [mem_singleton_iff.mp h']
      exact h.forks.2
  exact Mixed.joins_iff_unique_slice hf

theorem uniform (m n : ℕ) (hm : 3 ≤ m) (hn : m < n) :
    Results m n (root m n/n) (root m n/m) :=
  results (pair_explicit hm hn)

#print axioms nonisolated
#print axioms A4.metric_law
#print axioms uniform
#print axioms Pair.manifold
#print axioms Pair.exact_classification
#print axioms Pair.contact_rigid
#print axioms mixed_connections
#print axioms family_size
end PhaseFour
