module

public import SparseSurgery.BasisData
/- Adapted from shifted-cofactor-cancellation-lean, ShiftedCofactor/Mertens.lean, by Brice Pouly.
   Apache-2.0, commit f891ac6f67b81e72327cc8dfdf5a9efa1ac7792c. See docs/reuse.json. -/


/-! # A factorial bound and elementary Mertens estimates -/
open Finset
open scoped Classical
noncomputable section
namespace SparseSurgery
public section

variable {x y u v d m n k z p a b h j s : ℕ} {r t X Y : ℝ}

open Real Filter
open scoped Topology
variable {D A η c B L : ℝ} {P F G : Finset ℕ} {f : ℕ →* ℝ}

theorem weight_nonneg (p) : 0 ≤ weight p := div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)

theorem harmonic_Ioc (N : ℕ) : harmonicMass (Ioc 0 N) = harmonic N := by
  have he : Ioc 0 N=Icc 1 N := by ext; simp [Nat.succ_le_iff]
  simp [he,harmonicMass,harmonic_eq_sum_Icc]

theorem log_identity (hn : 0 < n) :
    log n = ∑ p ∈ n.primeFactors, (n.factorization p:ℝ)*log p := by
  have he : (n:ℝ)=∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
  have hp (p) (h : p ∈ n.primeFactors) : (p:ℝ)^n.factorization p ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors h).ne')
  exact (congrArg log he).trans (by rw [log_prod hp];simp_rw [log_pow])

theorem first_power (hp : p.Prime) : n/p ≤ n.factorial.factorization p := by
  rw [Nat.factorization_factorial hp (b:=Nat.log p n+2) (by omega)]
  simpa using single_le_sum (f:=fun i => n/p^i) (fun _ _ => Nat.zero_le _)
    (show 1 ∈ Ico 1 (Nat.log p n+2) by simp)

theorem log_prime_sum_nat (hn : 0<n) : (∑ p ∈ n.primesLE,weight p) ≤ 2*log n := by
  have hn' : (0:ℝ)<n := Nat.cast_pos.mpr hn
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n/2 by positivity)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ n.primesLE, (n.factorial.factorization p:ℝ)*log p := by
      apply sum_le_sum
      intro p h
      obtain ⟨hp,hq⟩ := Nat.mem_primesLE.mp h
      have ht : n ≤ 2*(n.factorial.factorization p)*p := by
        have hu : 1 ≤ n/p := Nat.div_pos hp hq.pos
        apply (Nat.lt_mul_div_succ n hq.pos).le.trans
        rw [mul_comm p]
        exact Nat.mul_le_mul_right _ (by have := first_power (n:=n) hq;omega)
      have hq' : (0:ℝ) < p := Nat.cast_pos.mpr hq.pos
      rw [weight,← mul_div_assoc,mul_div_right_comm]
      apply mul_le_mul_of_nonneg_right _ (log_natCast_nonneg _)
      rw [div_le_iff₀ hq']
      linarith [show (n:ℝ) ≤ 2*(n.factorial.factorization p)*p by exact_mod_cast ht]
    _ ≤ log n.factorial := by
      rw [log_identity (Nat.factorial_pos n)]
      apply sum_le_sum_of_subset_of_nonneg
      · intro p h
        obtain ⟨hp,hq⟩ := Nat.mem_primesLE.mp h
        exact Nat.mem_primeFactors.mpr ⟨hq,Nat.dvd_factorial hq.pos hp,n.factorial_ne_zero⟩
      · intros;exact mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)
    _ ≤ _ := by
      have ht := log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n))
        (show (n.factorial:ℝ) ≤ (n:ℝ)^n by exact_mod_cast Nat.factorial_le_pow n)
      rw [log_pow] at ht
      linarith

theorem log_prime_sum (hx : 1≤X) :
    (∑ p ∈ ⌊X⌋₊.primesLE, weight p) ≤ 2*log X := by
  have hh := Nat.floor_pos.mpr hx
  exact (log_prime_sum_nat hh).trans (mul_le_mul_of_nonneg_left
    (log_le_log (Nat.cast_pos.mpr hh) (Nat.floor_le (by linarith))) (by norm_num))

theorem rad_pos (hp : ∀ p ∈ P, Nat.Prime p) : 0 < rad P :=
  prod_pos (fun p h => (hp p h).pos)

theorem rad_sum :
    ∏ p ∈ P, (1+1/(p:ℝ)) = ∑ F ∈ P.powerset, 1/(rad F:ℝ) := by
  rw [prod_one_add];simp [rad,prod_inv_distrib]

theorem rad_moment (hp : ∀ p ∈ P, Nat.Prime p) :
    (∑ F ∈ P.powerset, log (rad F)/(rad F:ℝ)) ≤
      (∑ p ∈ P, weight p) * (∑ F ∈ P.powerset,1/(rad F:ℝ)) := by
  induction P using Finset.induction_on with
  | empty => simp [rad]
  | @insert p P h ih =>
    have hq := hp p (mem_insert_self _ _)
    have ht (q) (h : q ∈ P) := hp q (mem_insert_of_mem h)
    have he (F) (hF : F ∈ P.powerset) :
        log (rad (insert p F))/(rad (insert p F):ℝ) =
        weight p*(1/(rad F:ℝ))+1/(p:ℝ)*(log (rad F)/(rad F:ℝ)) := by
      have hr : rad (insert p F)=p*rad F :=
        prod_insert (fun h' => h (mem_powerset.mp hF h'))
      have hn := rad_pos (P:=F) (fun _ hw => ht _ (mem_powerset.mp hF hw))
      rw [hr,Nat.cast_mul,log_mul (Nat.cast_ne_zero.mpr hq.ne_zero)
        (Nat.cast_ne_zero.mpr hn.ne'),weight]
      ring
    rw [sum_powerset_insert h,sum_congr rfl he,sum_add_distrib,← mul_sum,← mul_sum,
      sum_insert h,← rad_sum (P:=insert p P),prod_insert h,rad_sum]
    have h₁ := ih ht
    have h₂ := mul_le_mul_of_nonneg_left h₁ (show (0:ℝ) ≤ 1/p by positivity)
    have h₃ := mul_nonneg (mul_nonneg (weight_nonneg p) (show (0:ℝ) ≤ 1/p by positivity))
      (show (0:ℝ) ≤ ∑ F ∈ P.powerset,1/(rad F:ℝ) by positivity)
    linarith
/-- Half the squarefree product mass lies below the fourth power. -/
theorem rad_bound (hx : 1<X) :
    ∏ p ∈ ⌊X⌋₊.primesLE, (1+1/(p:ℝ)) ≤ 2*(1+4*log X) := by
  let P := ⌊X⌋₊.primesLE
  have hp (p) (h : p ∈ P) := (Nat.mem_primesLE.mp h).2
  have hf (F) (h : F ∈ P.powerset) := rad_pos (P:=F)
    (fun q hq => hp _ (mem_powerset.mp h hq))
  let W := ∑ F ∈ P.powerset, 1/(rad F:ℝ)
  have hm := (rad_moment hp).trans
    (mul_le_mul_of_nonneg_right (log_prime_sum hx.le) (show 0≤W by unfold W;positivity))
  let T := {F ∈ P.powerset | (rad F:ℝ) ≤ X^4}
  have ht : (∑ F ∈ T, 1/(rad F:ℝ)) ≤ 1+4*log X := by
    have hh := harmonic_floor_le_one_add_log (X^4) (one_le_pow₀ hx.le)
    rw [log_pow,← harmonic_Ioc] at hh
    norm_num at hh
    apply le_trans _ hh
    apply sum_le_sum_of_injOn rad
    · have hi (F) (h : F ∈ T) : (rad F).primeFactors=F :=
        Nat.primeFactors_prod (fun q hq => hp _ (mem_powerset.mp (mem_filter.mp h).1 hq))
      exact fun F h G h' he => (hi _ h).symm.trans
        ((congrArg Nat.primeFactors he).trans (hi _ h'))
    · intro n h
      obtain ⟨F,hF,rfl⟩ := mem_image.mp h
      exact mem_Ioc.mpr ⟨hf _ (mem_filter.mp hF).1,Nat.le_floor (mem_filter.mp hF).2⟩
    · intros;exact le_rfl
    intros;positivity
  have he : 4*log X * W ≤
      4*log X*(∑ F ∈ T, 1/(rad F:ℝ)) + ∑ F ∈ P.powerset, log (rad F)/(rad F:ℝ) := by
    unfold W T
    rw [mul_sum,sum_filter,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro F h
    split
    · exact le_add_of_nonneg_right (div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _))
    next hn =>
      have ha := log_le_log (pow_pos (zero_lt_one.trans hx) 4) (not_le.mp hn).le
      rw [log_pow] at ha
      norm_num at ha
      rw [mul_zero,zero_add,← mul_div_assoc,mul_one]
      exact div_le_div_of_nonneg_right ha (Nat.cast_nonneg _)
  rw [rad_sum]
  apply le_of_mul_le_mul_left _ (log_pos hx)
  change log X*W ≤ _
  linarith [mul_le_mul_of_nonneg_left ht (log_pos hx).le]

end
end SparseSurgery
end
