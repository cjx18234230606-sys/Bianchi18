import PhaseFour

/-!
External checks for the manuscript. These three statements group selected
conclusions by their quantifiers. No extra dynamical hypotheses are used.
-/
noncomputable section
open Set Filter Topology VI VI.Pure MeasureTheory B4 B4.Mid B4.Mid.J4
open B18 (stableSet exactBasin Signs)
open Shooting18 (U)
open BianchiEra (ρ)
namespace Article

/-- Theorem A. The same eight cycles work for every subset, including
nonclosed subsets. Only the distance criterion uses the closure. -/
theorem classification (m n : ℕ) (hm : 3 ≤ m) (hn : m < n) :
    let u := root m n / n
    let v := root m n / m
    let G := enlarged m n u v
    let C := signed m n u
    (Set.range C).ncard = 8 ∧
    (∀ q : Space, q ∈ stableSet G ↔
      Interior q.val ∧ (∃ z ∈ Lift18.alpha (trajectory q), z.val = pole4 (K u)) ∧
      Isolated q u) ∧
    (∀ S : Set Space, S ⊆ G → ((exactBasin S).Nonempty ↔ ∃! σ, S = C σ)) ∧
    (∀ S : Set Space, S.Nonempty → S ⊆ G → ∀ q : Space,
      q ∈ stableSet S ↔ ∃! σ, q ∈ exactBasin (C σ) ∧ C σ ⊆ closure S) ∧
    ∀ S : Set Space, net m n u true false ⊆ S → S ⊆ G →
      stableSet S = stableSet G ∧ exactBasin S = ∅ := by
  have h := pair_explicit hm hn
  exact ⟨h.signed_eight, fun _ => h.isolation, fun _ => h.exact_classification,
    fun _ ne sub _ => h.stable_subset_iff ne sub,
    fun _ hl hu => ⟨h.stable_intermediate hl hu, h.exact_intermediate_empty hl hu⟩⟩

/-- Theorem B. One tuple of witnesses yields the trapped graph, rank
and equality for all signs. All differentiability is at finite depth. -/
theorem one_patch (m n : ℕ) (hm : 3 ≤ m) (hn : m < n) :
    let u := root m n / n
    ∃ κ > 0, ∃ (E : Z → Space) (r s L : ℝ) (f : W → ℝ),
      let x := mark m n u κ
      let D := slab x r s L
      ModelChart x E ∧ Surface (map4 m n κ E) x E r s L f ∧
      IsOpen D ∧ D.Nonempty ∧ ContDiffOn ℝ 1 (param E f) D ∧
      IsEmbedding (fun w : D => E (f w,w)) ∧
      (∀ w ∈ D, Module.finrank ℝ
        (LinearMap.range (fderiv ℝ (param E f) w).toLinearMap) = 3) ∧
      ∀ σ : Signs, exactBasin (signed m n u σ) =
        ⋃ t : ℚ, (fun w => trajectory (B18.flip σ (E (f w,w))) (-(t:ℝ))) '' D := by
  have h := pair_explicit hm hn
  obtain ⟨κ,hk,E,r,s,L,f,hchart,hs,_,hb⟩ := h.geometry
  obtain ⟨ho,hne,hc,he,hr⟩ := hs.embedded
  refine ⟨κ,hk,E,r,s,L,f,hchart,hs,ho,hne,hc,he,hr,?_⟩
  intro σ
  rw [hb]
  simp only [sheet,patch,image_image]

/-- Theorem C. Common constants precede the orbit. Both ratios are
realized by the same sequence for each choice of orbit and scale. -/
theorem two_ratios :
    ∃ ε > 0, ∃ R > 0, ∀ q : Space, Interior q.val →
      B18.vertex 0 ∈ Lift18.alpha (trajectory q) → B18.accumulates3 q →
      (∀ T δ : ℝ, 0 < δ → ∃ s > T, ∃ t > s,
        dist (trajectory q s) (B18.vertex 0) < δ ∧
        ε ≤ Metric.infDist (trajectory q t) B18.expanded) ∧
      ∀ r : ℝ, 0 < r → r ≤ R →
      ∃ (t : ℕ → ℝ) (z : ℕ → Space),
        r ≤ |t 0-U| ∧ |t 0-U| ≤ (ρ+1)*r ∧
        (∀ j, z j ∈ Lift18.alpha (trajectory q) ∩ B18.kas ∧
          (z j).val 0 = Passage.p5 (t j) ∧ (z j).val 1 = Passage.h5 (t j) ∧
          0 < (t 0-U)*(t j-U) ∧
          (ρ-1)*|t (j+1)-U| ≤ |t j-U| ∧ |t j-U| ≤ (ρ+1)*|t (j+1)-U|) ∧
        StrictAnti (fun j => |t j-U|) ∧ StrictAnti (fun j => dist (z j) (B18.vertex 0)) ∧
        Tendsto t atTop (𝓝 U) ∧ Tendsto z atTop (𝓝 (B18.vertex 0)) ∧
        Tendsto (fun j => (t (j+1)-U)/(t j-U)) atTop (𝓝 (1/ρ)) ∧
        Tendsto (fun j => dist (z (j+1)) (B18.vertex 0) / dist (z j) (B18.vertex 0))
          atTop (𝓝 ((287-17*Real.sqrt 285)/2)) := by
  obtain ⟨ε,hε,he⟩ := A4.excursions
  obtain ⟨R,hR,hl⟩ := A4.metric_law
  refine ⟨ε,hε,R,hR,?_⟩
  intro q hi hk ha
  refine ⟨he q hi hk ha,?_⟩
  intro r hp hr
  obtain ⟨t,z,h₁,h₂,hz,hd,_,hd',_,ht,ht',hl₁,hl₂⟩ :=
    hl r hp hr q (A4.exceptional_iff.mpr ⟨hi,hk,ha⟩)
  refine ⟨t,z,h₁,h₂,?_,hd,hd',ht,ht',hl₁,hl₂⟩
  intro j
  obtain ⟨hα,hk',hP,hH,_,hsg,hb⟩ := hz j
  exact ⟨⟨hα,hk'⟩,hP,hH,hsg,hb⟩

#print axioms classification
#print axioms one_patch
#print axioms two_ratios
end Article
