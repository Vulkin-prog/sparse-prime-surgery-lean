module

public import SparseSurgery.Mertens
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! # An elementary weighted Chebyshev inequality with the endpoint remainder -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
@[expose] public section


open Chebyshev

variable {η : ℝ}

theorem power_step (he : 0 < η) (he' : η ≤ 1) (n : ℕ) :
    η*((n:ℝ)+1)^(η-1) ≤ ((n:ℝ)+1)^η-(n:ℝ)^η := by
  have hn : (0:ℝ)<n+1 := by positivity
  have h₁ : (-1:ℝ) ≤ -1/((n:ℝ)+1) := by
    rw [le_div_iff₀ hn];linarith [Nat.cast_nonneg (α:=ℝ) n]
  have ht := rpow_one_add_le_one_add_mul_self h₁ he.le he'
  have hs := mul_le_mul_of_nonneg_right ht (rpow_nonneg hn.le η)
  have h₂ : 0 ≤ 1 + -1/((n:ℝ)+1) := by linarith
  rw [← Real.mul_rpow h₂ hn.le,

    show (1 + -1/((n:ℝ)+1))*((n:ℝ)+1) = n by field_simp;ring] at hs
  rw [Real.rpow_sub_one hn.ne']
  linarith [show (1+η*(-1/((n:ℝ)+1)))*((n:ℝ)+1)^η =
    ((n:ℝ)+1)^η-η*(((n:ℝ)+1)^η/((n:ℝ)+1)) by ring]

/-- Abel summation with the unused Chebyshev allowance carried into the next step. -/
theorem carry (he : 0 < η) (he' : η ≤ 1) (n : ℕ) :
    η*(∑ p ∈ n.primesLE,log p * (p:ℝ)^(η-1)) +
      η * (log 4*n - theta n)*((n:ℝ)+1)^(η-1) ≤
    log 4*(n:ℝ)^η := by
  induction n with
  | zero => simp [Real.zero_rpow he.ne']
  | succ n ih =>
    have ht : 0 ≤ log 4 * (n.succ:ℝ)-theta n.succ :=
      sub_nonneg.mpr (theta_le_log4_mul_x (Nat.cast_nonneg _))
    have hw := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_nonpos (show (0:ℝ)<n.succ by positivity)
        (show (n.succ:ℝ) ≤ n.succ+1 by linarith) (show η-1 ≤ 0 by linarith))
      (mul_nonneg he.le ht)
    apply le_trans (add_le_add le_rfl hw)
    have hs : (∑ p ∈ n.succ.primesLE, log p * (p:ℝ)^(η-1)) =
        (∑ p ∈ n.primesLE,log p*(p:ℝ)^(η-1))+(theta n.succ-theta n)*(n.succ:ℝ)^(η-1) := by
      rw [theta_eq_sum_primesLE_log,theta_eq_sum_primesLE_log,Nat.primesLE_succ]
      have h : n+1 ∉ n.primesLE := by simp [Nat.mem_primesLE]
      split
      · rw [sum_insert h,sum_insert h];ring
      · ring
    rw [hs,Nat.cast_succ]
    have hd := mul_le_mul_of_nonneg_left (power_step he he' n)
      (show 0 ≤ log 4 by positivity)
    linarith

/-- A real cut-off is allowed. -/
theorem shifted_chebyshev (he : 0 < η) (he' : η ≤ 1) {X : ℝ} (hx : 0 ≤ X) :
    η*(∑ p ∈ ⌊X⌋₊.primesLE, log p * (p:ℝ)^(η-1)) ≤ log 4 * X^η := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (Nat.cast_nonneg ⌊X⌋₊) (Nat.floor_le hx) he.le) (show 0≤log 4 by positivity))
  apply le_trans _ (carry he he' ⌊X⌋₊)
  apply le_add_of_nonneg_right
  exact mul_nonneg (mul_nonneg he.le (sub_nonneg.mpr
    (theta_le_log4_mul_x (Nat.cast_nonneg _)))) (by positivity)

end
end SparseSurgery
end
