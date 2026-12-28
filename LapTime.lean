import ActualLap
open Filter
open scoped Topology
open Lift18.Lap (Z)

noncomputable section
namespace VI.Signed

private def durationTable : Fin 18 → ℝ :=
  ![0 + (4/15) * R,
    490/663 + (446/3315) * R,
    35431/8177 + (39853/122655) * R,
    4393/481 + (817/1443) * R,
    84/13 + (102/247) * R,
    159/13 + (183/247) * R,
    4868/481 + (898/1443) * R,
    227711/8177 + (203797/122655) * R,
    24620/663 + (7304/3315) * R,
    5130/47 + (4562/705) * R,
    107464/799 + (19100/2397) * R,
    153141/1411 + (27221/4233) * R,
    269737/1909 + (47939/5727) * R,
    2496/23 + (42146/6555) * R,
    3575/23 + (60359/6555) * R,
    214542/1909 + (38132/5727) * R,
    279301/1411 + (49637/4233) * R,
    2622/17 + (466/51) * R]

set_option maxHeartbeats 5000000 in
private theorem durationTable_eq (i : Fin 18) :
    duration i (v i) = durationTable i := by
  apply (div_eq_iff (outgoing_pos i).ne').mpr
  have h := R_bounds.2.2
  fin_cases i <;>
    norm_num [v,entry,axis,baseRates,exponents,P,H,point,durationTable] <;> linarith only [h]

set_option maxHeartbeats 5000000 in
theorem sum_durations :
    (∑ i : Fin 18, duration i (v i)) = 1330 + 238 / 3 * R := by
  simp only [durationTable_eq]
  norm_num [Fin.sum_univ_succ,durationTable]
  ring

theorem Approach.elapsed_by_b {δ d M : ℝ} {z : ℕ → Z}
    (h : Approach d M z) (s : PatchSize δ d M) :
    Tendsto (fun n => elapsed δ (z n) / (z n).2.2) atTop
      (𝓝 ((1330 + 238 / 3 * R) / 6)) := by
  let t := fun (n k : ℕ) => markTime δ (states δ z) k n
  let F := fun (i : Fin 18) (n : ℕ) =>
    (t n (i.val+1) - t n i.val) / scale z n
  have hv (i : Fin 18) : Tendsto (F i) atTop (𝓝 (duration i (v i))) :=
    (h.pass s i).duration_limit
  rw [← sum_durations]
  apply ((tendsto_finsetSum Finset.univ (fun i _ => hv i)).div_const 6).congr
  intro n
  dsimp only [F]
  rw [← Finset.sum_div,Fin.sum_univ_eq_sum_range (fun k => t n (k+1) - t n k) 18,
    Finset.sum_range_sub,show t n 0 = 0 from rfl,sub_zero]
  change (elapsed δ (z n) / ((z n).2.2 / 6)) / 6 = _
  rw [div_div_eq_mul_div, div_right_comm, mul_div_cancel_right₀ _ (by norm_num : (6:ℝ) ≠ 0)]

#print axioms sum_durations
#print axioms Approach.elapsed_by_b
end VI.Signed
