module

public import SparseSurgery.Chebyshev

/-! # Uniform Rankin factors and explicit constants -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
@[expose] public section


variable {η X : ℝ}

theorem half_scale {v : ℝ} (hv : 0 ≤ v) :
    v^2*exp (v/2) ≤ 16 * exp v := by
  have hh : v ≤ 4*exp (v/4) := by linarith [Real.add_one_le_exp (v/4)]
  calc
    _ ≤ (4*exp (v/4))^2 * exp (v/2) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv hh 2) (by positivity)
    _ = _ := by rw [mul_pow,sq (exp _),← exp_add,mul_assoc,← exp_add];ring_nf

theorem site_charge {p : ℕ} (hp : p.Prime) (he : 0 < η) (hx : 1<X) :
    log (1+(p:ℝ)^(η-1)) ≤ log (1+1/(p:ℝ))+
    (η*exp (η*log X/2)*weight p + (2/log X)*(log p*(p:ℝ)^(η-1))) := by
  have hp₀ : (0:ℝ)<p := Nat.cast_pos.mpr hp.pos
  have hp₁ : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  have h₁ := log_pos hp₁
  have h₂ := log_pos hx
  have ht : 1/(p:ℝ) ≤ (p:ℝ)^(η-1) := by
    rw [rpow_sub_one hp₀.ne']
    exact div_le_div_of_nonneg_right (Real.one_le_rpow hp₁.le he.le) hp₀.le
  have hc : log (1+(p:ℝ)^(η-1))-log (1+1/(p:ℝ)) ≤ (p:ℝ)^(η-1)-1/p := by
    rw [← log_div (by positivity) (by positivity)]
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show (0:ℝ) ≤ 1/p by positivity)]
  rw [← sub_le_iff_le_add']
  apply hc.trans
  by_cases hb : log p ≤ log X/2
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [rpow_sub_one hp₀.ne',← sub_div,weight,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp₀.le
    rw [rpow_def_of_pos hp₀]
    have ha := mul_le_mul_of_nonneg_right (add_one_le_exp (-(log p*η))) (exp_pos (log p*η)).le
    rw [← exp_add,neg_add_cancel,exp_zero] at ha
    have hg := mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (show log p*η≤η*log X/2 by nlinarith)) (mul_pos h₁ he).le
    linarith
  · apply le_add_of_nonneg_of_le (by unfold weight; positivity)
    have hw : 1 ≤ 2/log X * log p := by
      rw [div_mul_eq_mul_div,le_div_iff₀ h₂];linarith
    rw [← mul_assoc]
    exact (sub_le_self _ (by positivity)).trans (le_mul_of_one_le_left (by positivity) hw)

/-- Uniform real Euler-product estimate for every positive tilt at most one. -/
theorem euler_log (he : 0 < η) (he' : η ≤ 1) (hx : 1<X) :
    log (∏ p ∈ ⌊X⌋₊.primesLE, (1+(p:ℝ)^(η-1))) ≤
      log (2*(1+4*log X))+38*exp (η*log X)/(η*log X) := by
  let P := ⌊X⌋₊.primesLE
  have h₂ := log_pos hx
  have hm := log_le_log (prod_pos fun p _ => by positivity) (rad_bound hx)
  rw [log_prod (fun p _ => by positivity)] at hm
  have hs := sum_le_sum (s:=P) (fun p hp => site_charge (Nat.mem_primesLE.mp hp).2 he hx)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum] at hs
  rw [log_prod (fun p _ => by positivity)]
  refine hs.trans (add_le_add hm ?_)
  suffices η*exp (η*log X/2)*(2*log X)+(2/log X)*
      (∑ p ∈ P, log p*(p:ℝ)^(η-1)) ≤ 38*exp (η*log X)/(η*log X) from
    le_trans (add_le_add (mul_le_mul_of_nonneg_left (log_prime_sum hx.le)
      (by positivity)) le_rfl) this
  rw [le_div_iff₀ (by positivity)]
  have hq := shifted_chebyshev he he' (zero_lt_one.trans hx).le
  rw [rpow_def_of_pos (zero_lt_one.trans hx),mul_comm (log X)] at hq
  have hq' : η*(∑ p ∈ P,log p * (p:ℝ)^(η-1)) ≤ 3 * exp (η*log X) :=
    hq.trans (mul_le_mul_of_nonneg_right
      (by linarith [log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num)]) (by positivity))
  rw [add_mul,mul_assoc (2 / log X),show ∀ a : ℝ, 2/log X*(a*(η*log X)) = 2*(η*a)
    from fun a => by field_simp]
  linarith [half_scale (mul_pos he h₂).le]

end
end SparseSurgery
end
