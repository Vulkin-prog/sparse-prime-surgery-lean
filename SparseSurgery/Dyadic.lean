module

public import SparseSurgery.BasisData
public import SparseSurgery.Pack

/-! # Integral dyadic windows, right endpoints and power metrics -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {L c a : ℝ} {N : ℕ}

theorem quota_margin (h : large L) :
    2*L+2 ≤ exp (unitScale L/8) := by
  have hL := h.1
  have hj := h.2.1
  have ht : 1≤L := by linarith [log_le_sub_one_of_pos hL]
  calc
    _ ≤ exp 4*exp (log L) := by
      rw [exp_log hL]
      nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp 4) hL.le]
    _ ≤ _ := by rw [← exp_add,exp_le_exp];linarith [unit_ge h]

theorem quota_grows (h : large L) : ⌊L⌋₊ ≤ quota L :=
  Nat.floor_mono (by linarith [h.1,quota_margin h])

theorem dyadic (h : large (log N)) (_hc : 0<c) (hc' : c≤1) (ha : 0≤a)
    (hmax : a+4 ≤ c*height (log N)-2*unitScale (log N)) :
    0<order (log N) a ∧ 0<window (log N) a / 2 ∧ window (log N) a ≤ N ∧
      (N:ℝ)+1 ≤ ((window (log N) a/2:ℕ):ℝ)*capacity (log N) c ∧
      (sites (order (log N) a) (quota (log N)):ℝ) ≤ room (log N) := by
  let L := log N
  have hL : 0<L := h.1
  have hN : (0:ℝ)<N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun e => by simp [large,e] at h)
  obtain ⟨hb,_,hu,ht⟩ := height_bounds h
  have hj : 0<log (log N) := by linarith [h.2.1]
  have hx : 0<height (log N) := by linarith [mul_pos hj (show 0<unitScale (log N) by linarith)]
  have hv : a+4≤L/2 := by
    unfold L
    linarith [mul_le_of_le_one_left hx.le hc']
  have hl : 1≤L-a := by linarith
  have hp : 0<log 2 := by linarith [log_two_gt_d9]
  have hℓ : 0<order L a := Nat.floor_pos.mpr ((le_div_iff₀ hp).mpr (by linarith [log_two_lt_d9]))
  have hn : (order L a:ℝ)*log 2 ≤ L-a :=
    (le_div_iff₀ hp).mp (Nat.floor_le (by exact div_nonneg (by linarith) hp.le))
  have hr : L-a < ((order L a:ℝ)+1)*log 2 :=
    (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have he : (window L a:ℝ) = exp ((order L a:ℝ)*log 2) := by
    rw [exp_natCast_mul,exp_log (by norm_num : (0:ℝ)<2),window]
    push_cast
    rfl
  have hD : 2*(window L a/2) = window L a := Nat.mul_div_cancel'
    (dvd_pow_self 2 hℓ.ne')
  have hD' : 2*((window L a/2:ℕ):ℝ) = (window L a:ℝ) := by exact_mod_cast hD
  have hw : 0<window L a := pow_pos (by decide) _
  refine ⟨hℓ,by change 0<window L a/2;omega,?_,?_,?_⟩
  · apply Nat.cast_le (α:=ℝ) |>.mp
    change (window L a:ℝ) ≤ N
    rw [he,← le_log_iff_exp_le hN]
    exact hn.trans (sub_le_self _ ha)
  · change (N:ℝ)+1 ≤ ((window L a/2:ℕ):ℝ)*capacity L c
    change a+4 ≤ c*height L-2*unitScale L at hmax
    have h₂ : 4*(N:ℝ) ≤ (window L a:ℝ)*capacity L c := by
      rw [he,capacity,← exp_add]
      apply le_trans (b:=exp 3*exp L)
      · rw [show exp L=N from exp_log hN]
        exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp 3]) hN.le
      rw [← exp_add,exp_le_exp]
      linarith [log_two_lt_d9]
    rw [← hD'] at h₂
    have : (1:ℝ) ≤ N := Nat.one_le_cast.mpr (Nat.cast_pos.mp hN)
    linarith
  · change (sites (order L a) (quota L):ℝ) ≤ room L
    have hs : (order L a:ℝ) ≤ 2*L := by
      nlinarith [mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (order L a))]
    have hu' : 2*L+2 ≤ exp (unitScale L/8) := quota_margin h
    have hq : (quota L:ℝ) ≤ exp (unitScale L/8) := Nat.floor_le (by positivity)
    rw [sites,room,show unitScale L/4=unitScale L/8+unitScale L/8 by ring,exp_add]
    push_cast
    nlinarith [mul_le_mul hq
      (show (order L a:ℝ)+1 ≤ exp (unitScale L/8)-1 by linarith)
      (by positivity) (by positivity)]

end
end SparseSurgery
end
