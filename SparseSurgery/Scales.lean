module

public import SparseSurgery.BasisData
public import SparseSurgery.Rankin

/-! # A second-order gain beyond the square-root endpoint -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


theorem eventually_large : ∀ᶠ L : ℝ in atTop, large L := by
  exact (eventually_gt_atTop _).and ((tendsto_log_atTop.eventually (eventually_ge_atTop _)).and
    ((tendsto_log_atTop.comp tendsto_log_atTop).eventually (eventually_ge_atTop _)))

variable {L : ℝ}

theorem unit_eq (h : large L) : 2*log L*unitScale L^2=L := by
  obtain ⟨hL,hj,_⟩ := h
  have h : 0<log L := by linarith
  rw [unitScale,sq_sqrt (by positivity)]
  field_simp

theorem unit_ge (h : large L) : 100*log L ≤ unitScale L := by
  obtain ⟨hL,hj,_⟩ := h
  have h : 0<log L := by linarith
  have h₀ := Real.pow_div_factorial_le_exp (log L) h.le 4
  rw [exp_log hL] at h₀
  norm_num [Nat.factorial] at h₀
  apply le_sqrt_of_sq_le
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right hj (pow_pos h 3).le]

theorem unit_top : Tendsto unitScale atTop atTop := by
  apply tendsto_atTop_mono' _ _ ((tendsto_log_atTop).const_mul_atTop (by norm_num : (0:ℝ)<100))
  exact eventually_large.mono fun _ h => unit_ge h

theorem height_bounds (h : large L) :
    log L*unitScale L + unitScale L ≤ height L ∧ height L ≤ 2*log L*unitScale L ∧
    100 ≤ unitScale L ∧ 2*height L ≤ L := by
  have hu := unit_ge h
  have hj : 1≤log L := by linarith [h.2.1]
  have ha := log_le_sub_one_of_pos (zero_lt_one.trans_le hj)
  have hu' : 100 ≤ unitScale L := by linarith
  have hh : height L ≤ 2*log L*unitScale L := by
    unfold height
    exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  refine ⟨?_,hh,hu',?_⟩
  · unfold height
    linarith [mul_le_mul_of_nonneg_right h.2.2 (by linarith : 0 ≤ unitScale L)]
  · linarith [unit_eq h,mul_nonneg (mul_pos (zero_lt_one.trans_le hj)
      (show 0<unitScale L by linarith)).le (show 0 ≤ unitScale L-2 by linarith)]

theorem tilt_range (h : large L) :
    log L / 2 ≤ height L/L * height L ∧
    2*(height L/L * height L) ≤ log L + log (log L) - 13 := by
  have hj : 0<log L := by linarith [h.2.1]
  have hu : 0<unitScale L := by linarith [unit_ge h]
  have g : 0<2*log L*unitScale L^2 := by positivity
  have he : height L/L * height L =
      (log L + log (log L)/2-7)^2/(2*log L) := by
    unfold height
    rw [div_mul_eq_mul_div]
    conv_lhs => arg 2; rw [← unit_eq h]
    field_simp
  rw [he]
  have ht : (log (log L))^2 ≤ 4*log L := by
    have hb := Real.pow_div_factorial_le_exp _ (show 0≤log (log L) by linarith [h.2.2]) 2
    rw [exp_log hj] at hb
    norm_num [Nat.factorial] at hb
    linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    nlinarith [pow_le_pow_left₀ hj.le
      (show log L ≤ log L + log (log L)/2-7 by linarith [h.2.2]) 2]
  · rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [h.2.2]

theorem tilted_exp (h : large L) :
    exp (height L/L * height L) ≤ log L*unitScale L/150 := by
  have hj : 0<log L := by linarith [h.2.1]
  have hu : 0<unitScale L := by linarith [unit_ge h]
  have hv := (tilt_range h).2
  have hx : 300 ≤ exp 6 := by
    have he : exp 6 = (exp 1)^6 := by rw [← Real.exp_natCast_mul];norm_num
    rw [he]
    have hm := pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 6
    norm_num at hm
    linarith
  have he : (exp (height L/L * height L)*exp 6)^2 ≤ L*log L := by
    rw [← exp_add,sq,← exp_add,← exp_log h.1]
    conv_rhs => arg 2; rw [← exp_log (show 0<log (exp (log L)) by rwa [exp_log h.1])]
    rw [← exp_add,exp_log h.1,exp_le_exp]
    linarith
  have hh : exp (height L/L * height L)*exp 6 ≤ 2*(log L * unitScale L) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right
      (show L ≤ 2*(2*log L*unitScale L^2) by linarith [unit_eq h,h.1]) hj.le]
  linarith [mul_le_mul_of_nonneg_left hx (exp_pos (height L/L * height L)).le]

end
end SparseSurgery
end
