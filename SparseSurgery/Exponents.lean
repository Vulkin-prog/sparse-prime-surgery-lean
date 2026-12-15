module

public import SparseSurgery.BasisData
public import SparseSurgery.Windows

/-! # The same Euler-product cost for every power metric -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {L c : ℝ}

theorem cutoff_fee (hc : 0<c) (L : ℝ) :
    (cutoff L c)^(-(c^2)) = exp (-(c*height L)) := by
  unfold cutoff
  rw [rpow_def_of_pos (exp_pos _),log_exp]
  congr 1
  field_simp

theorem cutoff_large (h : large L) (hc : 0<c) (hc' : c≤1) :
    exp (height L) ≤ cutoff L c := by
  have hj : 0<log L := by linarith [h.2.1]
  have hu : 0<unitScale L := by linarith [unit_ge h]
  have ht : 0<height L := by linarith [(height_bounds h).1,mul_pos hj hu]
  exact exp_le_exp.mpr (le_div_iff₀ hc |>.mpr (mul_le_of_le_one_right ht.le hc'))

theorem power_euler (h : large L) (hc : 0<c) (hc' : c≤1) :
    log (∏ p ∈ ⌊cutoff L c⌋₊.primesLE, (1+(p:ℝ)^(c*height L/L-1))) ≤
    2*unitScale L/3 - log c := by
  obtain ⟨ha,_,hu',hd⟩ := height_bounds h
  have hL := h.1
  have hj : 0<log L := by linarith [h.2.1]
  have hu : 0<unitScale L := by linarith
  have ht : 0<height L := by linarith [mul_pos hj hu]
  have hv : 0<height L/L*height L := by positivity
  have hm : c*height L/L≤1 := (div_le_one hL).mpr
    (by linarith [mul_le_of_le_one_left ht.le hc'])
  apply (euler_log (by positivity) hm (one_lt_exp_iff.mpr (div_pos ht hc))).trans
  rw [log_exp,show c*height L/L*(height L/c)=height L/L*height L by field_simp]
  have hlog : log (2*(1+4*(height L/c))) ≤ unitScale L/10-log c := by
    have hx : 1≤L := by linarith
    have hs := log_le_log (by positivity : 0<2*(1+4*(height L/c)))
      (show 2*(1+4*(height L/c)) ≤ 10*L/c by field_simp;linarith)
    rw [Real.log_div (by positivity) hc.ne',Real.log_mul (by norm_num) hL.ne'] at hs
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num),unit_ge h,h.2.1]
  have he : 38*exp (height L/L*height L)/(height L/L*height L) ≤
      13*unitScale L/25 := by
    rw [div_le_iff₀ hv]
    linarith [tilted_exp h,mul_le_mul_of_nonneg_right (tilt_range h).1 hu.le,
      mul_pos hj hu]
  linarith

theorem power_scarce (h : large L) (hc : 0<c) (hc' : c≤1)
    (hs : -log c ≤ unitScale L/4) :
    (#(bad (2*exp L) (cutoff L c)):ℝ) ≤ exp (L-c*height L+unitScale L) := by
  obtain ⟨ha,_,hu',hd⟩ := height_bounds h
  have hL := h.1
  have hj : 0<log L := by linarith [h.2.1]
  have hu : 0<unitScale L := by linarith
  have ht : 0<height L := by linarith [mul_pos hj hu]
  have hη : c*height L/L ≤ 1/2 := (div_le_iff₀ hL).mpr
    (by linarith [mul_le_of_le_one_left ht.le hc'])
  have he := (log_le_iff_le_exp (prod_pos fun _ _ => by positivity)).mp (power_euler h hc hc')
  have hx : (2*exp L)^(1-c*height L/L) ≤ exp (1+L-c*height L) := by
    rw [rpow_def_of_pos (by positivity),exp_le_exp,log_mul (by norm_num) (by positivity),log_exp]
    have ht' := mul_le_mul_of_nonneg_right
      (log_le_sub_one_of_pos (show (0:ℝ)<2 by norm_num))
      (show 0≤1-c*height L/L by linarith)
    linarith [div_mul_cancel₀ (c*height L) hL.ne',div_pos (mul_pos hc ht) hL]
  apply (rankin (by positivity) hη _).trans
  apply le_trans (mul_le_mul hx he (by positivity) (by positivity))
  rw [← exp_add,exp_le_exp]
  linarith

theorem power_bounds (h : large L) (hc : 0<c) (hc' : c≤1)
    (hs : -log c ≤ unitScale L/4) :
    (8*room L*(#(bad (2*exp L) (cutoff L c)):ℝ))*capacity L c ≤ exp L ∧
    8*capacity L c*(room L)^2 ≤ cutoff L c ∧
    (8*capacity L c*(room L)^2)*capacity L c ≤ exp L ∧
    capacity L c*room L*(cutoff L c)^(-(c^2)) ≤ exp (-unitScale L) := by
  obtain ⟨ha,_,hu',hd⟩ := height_bounds h
  have hj : 0<log L := by linarith [h.2.1]
  have hu : 0<unitScale L := by linarith
  have ht : 0<height L := by linarith [mul_pos hj hu]
  have hx : c*height L≤height L := mul_le_of_le_one_left ht.le hc'
  have he : 8 ≤ exp 8 := by linarith [add_one_le_exp 8]
  unfold room capacity
  rw [cutoff_fee hc]
  refine ⟨?_,?_,?_,?_⟩
  · apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_right he (exp_pos _).le) (power_scarce h hc hc' hs)
        (by positivity) (by positivity)) (by positivity))
    simp only [← exp_add,exp_le_exp]
    linarith
  · apply le_trans _ (cutoff_large h hc hc')
    apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
      (exp_pos _).le) (by positivity))
    simp only [sq,← exp_add,exp_le_exp]
    linarith
  · apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he (exp_pos _).le) (by positivity)) (by positivity))
    simp only [sq,← exp_add,exp_le_exp]
    linarith
  simp only [← exp_add,exp_le_exp]
  linarith

end
end SparseSurgery
end
