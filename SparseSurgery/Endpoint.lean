module

public import SparseSurgery.Scales

/-! # Quantitative scarcity of deficient sites -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
@[expose] public section


variable {L : ℝ}

theorem endpoint_euler (h : large L) :
    log (∏ p ∈ ⌊exp (height L)⌋₊.primesLE,(1+(p:ℝ)^(height L/L-1))) ≤
      2*unitScale L/3 := by
  obtain ⟨ha,hb,hc,hd⟩ := height_bounds h
  have hj : 0<log L := by linarith [h.2.1]
  have hL : 0<L := h.1
  have hu : 0<unitScale L := by linarith
  have ht : 0<height L := by linarith [mul_pos hj hu]
  have hv : 0<height L/L*height L := by positivity
  apply (euler_log (div_pos ht hL) ((div_le_one hL).mpr (by linarith))
    (one_lt_exp_iff.mpr ht)).trans
  rw [log_exp]
  have hlog : log (2*(1+4*height L)) ≤ unitScale L/10 := by
    have hx : 1≤L := by linarith
    have hs := log_le_log (by positivity : 0<2*(1+4*height L))
      (show 2*(1+4*height L) ≤ 10*L by linarith)
    rw [Real.log_mul (by norm_num) hL.ne'] at hs
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num),unit_ge h,h.2.1]
  have he : 38*exp (height L/L*height L)/(height L/L*height L) ≤
      13*unitScale L/25 := by
    rw [div_le_iff₀ hv]
    linarith [tilted_exp h,mul_le_mul_of_nonneg_right (tilt_range h).1 hu.le,
      mul_pos hj hu]
  linarith

/-- The improved scale exceeds any fixed multiple of the published one. -/
theorem beats_fixed (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, C*exp (√(L*log L/2)) ≤ (lengthAt L:ℝ) := by
  filter_upwards [eventually_large,unit_top.eventually (eventually_ge_atTop (C+1)),
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop 18)] with L h hu hv
  change 18 ≤ log (log L) at hv
  have hj : 0<log L := by linarith [h.2.1]
  have hp : 0<unitScale L := by linarith [unit_ge h]
  have hi : √(L*log L/2) = log L * unitScale L := by
    rw [← sqrt_sq (mul_pos hj hp).le]
    congr 1
    linarith [congrArg (fun x => x * log L) (unit_eq h)]
  rw [hi]
  have he : (C+1)*exp (log L*unitScale L) ≤ exp (height L - unitScale L) := by
    calc
      _ ≤ exp (unitScale L)*exp (log L*unitScale L) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (unitScale L)]) (by positivity)
      _ ≤ _ := by rw [← exp_add,exp_le_exp];unfold height;linarith [mul_le_mul_of_nonneg_right hv hp.le]
  unfold lengthAt
  linarith [Nat.lt_floor_add_one (exp (height L - unitScale L)),
    Real.add_one_le_exp (log L*unitScale L),mul_pos hj hp]

theorem length_bound (h : large L) :
    1 ≤ lengthAt L ∧ 2*(lengthAt L:ℝ) ≤ exp L ∧
    (lengthAt L:ℝ)/exp (height L) ≤ exp (-unitScale L) := by
  obtain ⟨ha,_,hc,hd⟩ := height_bounds h
  have hj : 0<log L := by linarith [h.2.1]
  have hu : 0<unitScale L := by linarith
  have hy : 0<height L - unitScale L := by linarith [mul_pos hj hu]
  have ht : (lengthAt L:ℝ) ≤ exp (height L - unitScale L) := Nat.floor_le (by positivity)
  refine ⟨Nat.floor_pos.mpr (one_le_exp_iff.mpr hy.le),?_,?_⟩
  · calc
      _ ≤ exp 1*exp (height L - unitScale L) :=
        mul_le_mul (by linarith [Real.add_one_le_exp 1]) ht (by positivity) (by positivity)
      _ ≤ _ := by rw [← exp_add,exp_le_exp];linarith
  · rw [div_le_iff₀ (by positivity),← exp_add,neg_add_eq_sub]
    exact ht

/-- An explicit exponential saving survives multiplication by the block length. -/
theorem scarce (h : large L) :
    (lengthAt L:ℝ) * (#(bad (2*exp L) (exp (height L))):ℝ) ≤
      exp L * exp (-unitScale L/4) := by
  obtain ⟨ha,_,hc,hd⟩ := height_bounds h
  have hL := h.1
  have hj : 0<log L := by linarith [h.2.1]
  have hu : 0<unitScale L := by linarith
  have ht : 0<height L := by linarith [mul_pos hj hu]
  have hη : height L / L ≤ 1/2 := (div_le_iff₀ hL).mpr (by linarith)
  have hc' := rankin (show 0≤2*exp L by positivity) hη (exp (height L))
  have he := (log_le_iff_le_exp (prod_pos fun _ _ => by positivity)).mp (endpoint_euler h)
  have hx : (2*exp L)^(1-height L/L) ≤ exp (1+L-height L) := by
    rw [rpow_def_of_pos (by positivity),exp_le_exp,log_mul (by norm_num) (by positivity),log_exp]
    have ht' := mul_le_mul_of_nonneg_right
      (log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num))
      (show 0≤1-height L/L by linarith)
    linarith [div_mul_cancel₀ (height L) hL.ne',div_pos ht hL]
  have hb : (lengthAt L:ℝ) ≤ exp (height L - unitScale L) := Nat.floor_le (by positivity)
  apply le_trans (mul_le_mul hb (hc'.trans (mul_le_mul hx he (by positivity) (by positivity)))
    (by positivity) (by positivity))
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith

end
end SparseSurgery
end
