module

public import SparseSurgery.Normal

/-! # Orthogonality to bounded periodic weights by disjoint shifts -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
@[expose] public section


variable {f : ℕ → ℤ} {A : Finset ℕ} {u w : ℕ → ℝ} {K q : ℕ}

/-- Squared norm of a short sum of translates under an entrywise Gram bound. -/
theorem square_sum (u : ℕ → ℕ → ℝ) (K N : ℕ) (hK : 0<K)
    (h : ∀ i ∈ range K, ∀ j ∈ range K,
      (∑ n ∈ range N, u i n * u j n) ≤ (if i=j then (N:ℝ) else 0)+(N:ℝ)/K) :
    (∑ n ∈ range N, (∑ i ∈ range K, u i n)^2) ≤ K*(2*(N:ℝ)) := by
  have hz : (K:ℝ) ≠ 0 := by positivity
  have he : (∑ n ∈ range N, (∑ i ∈ range K, u i n)^2) =
      ∑ i ∈ range K, ∑ j ∈ range K, ∑ n ∈ range N, u i n*u j n := by
    simp_rw [sq,sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_comm)
  rw [he]
  apply le_trans _ (show (∑ _ ∈ range K, 2*(N:ℝ)) ≤ K*(2*(N:ℝ)) by simp)
  refine sum_le_sum fun i hi => (sum_le_sum (h i hi)).trans ?_
  rw [sum_add_distrib,sum_ite_eq,ite_eq_left hi,sum_const,card_range,nsmul_eq_mul,
    mul_div_cancel₀ _ hz,two_mul]

theorem translates (hf : Signs f) (hn : Normal f) (ha : A.Nonempty)
    (hq : 0<q) (hK : 0<K) :
    ∀ᶠ N : ℕ in atTop, (∑ n ∈ range N, (∑ i ∈ range K, obs f A (n+i*q))^2)
      ≤ K*(2*(N:ℝ)) := by
  suffices h : ∀ᶠ N : ℕ in atTop, ∀ i ∈ range K, ∀ j ∈ range K,
      (∑ n ∈ range N, obs f A (n+i*q) * obs f A (n+j*q)) ≤
        (if i=j then (N:ℝ) else 0)+(N:ℝ)/K from
    h.mono fun N h => square_sum (fun i n => obs f A (n+i*q)) K N hK h
  refine (eventually_all_finset _).mpr fun i _ => (eventually_all_finset _).mpr fun j _ => ?_
  by_cases h : i=j
  · subst j
    refine Eventually.of_forall fun N => ?_
    simp only [← sq,obs_sq hf,ite_true,sum_const,card_range,nsmul_eq_mul,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  have he : i*q ≠ j*q := fun hh => h (Nat.eq_of_mul_eq_mul_right hq hh)
  filter_upwards [shifted_pair hf hn ha he (1/(K:ℝ)) (by positivity)] with N hN
  rw [ite_eq_right h,zero_add]
  exact (le_abs_self _).trans (hN.trans (by rw [one_div,div_eq_inv_mul]))

theorem weighted_shift (hw : ∀ n, |w n|≤1) (hu : ∀ n, |u n| ≤ 1)
    (hp : ∀ n i : ℕ, w (n+i*q)=w n) (K N : ℕ) :
    |K*(∑ n ∈ range N, w n*u n) - ∑ n ∈ range N, w n*(∑ i ∈ range K, u (n+i*q))| ≤
      K*(2*((K:ℝ)*q)) := by
  have h (i) (hi : i ∈ range K) :
      |(∑ n ∈ range N, w n*u n)-∑ n ∈ range N,w n*u (n+i*q)| ≤ 2*((K:ℝ)*q) := by
    have hb (n) : |w n * u n| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (hw n) (hu n) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have ht := translated_sum _ hb (i*q) N
    simp only [hp,Nat.cast_mul] at ht
    exact ht.trans (by gcongr; exact (mem_range.mp hi).le)
  have hs := (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)
  simp only [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hs
  rw [show (∑ n ∈ range N, w n*(∑ i ∈ range K, u (n+i*q))) =
      ∑ i ∈ range K,∑ n ∈ range N,w n*u (n+i*q) by simp_rw [mul_sum];rw [sum_comm]]
  exact hs

/-- Periodic bounded weights preserve cancellation, uniformly in the weight for fixed period. -/
theorem periodic (hf : Signs f) (hn : Normal f) (ha : A.Nonempty)
    (hq : 0<q) (hw : ∀ n, |w n|≤1) (hp : ∀ n i : ℕ, w (n+i*q)=w n) :
    Vanishes (fun n => w n*obs f A n) := by
  intro ε he
  obtain ⟨K,hK⟩ := exists_nat_gt (8/ε^2)
  have hk : 0<K := Nat.cast_pos.mp ((by positivity : 0<8/ε^2).trans hK)
  have hk' : (0:ℝ)<K := Nat.cast_pos.mpr hk
  rw [div_lt_iff₀ (by positivity)] at hK
  filter_upwards [translates hf hn ha hq hk,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (4*K*q/ε)] with N hN hb
  change 4*(K:ℝ)*q/ε ≤ N at hb
  rw [div_le_iff₀ he] at hb
  let z := fun n => ∑ i ∈ range K,obs f A (n+i*q)
  have ha' : (∑ n ∈ range N,w n^2) ≤ N := by
    have hh (n : ℕ) : w n ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (hw n) 2).trans_eq (one_pow _)
    simpa using sum_le_sum (s:=range N) (fun n _ => hh n)
  have hc : |∑ n ∈ range N, w n*z n| ≤ K*(ε*N/2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    apply (sum_mul_sq_le_sq_mul_sq (range N) w z).trans
    apply le_trans (mul_le_mul ha' hN (by positivity) (by positivity))
    linarith [mul_le_mul_of_nonneg_right hK.le (by positivity : 0≤(K:ℝ)*N^2)]
  have hs := weighted_shift hw (fun n => (obs_abs hf A n).le) hp K N
  apply le_of_mul_le_mul_left _ hk'
  rw [← abs_of_pos hk',← abs_mul,abs_of_pos hk']
  exact (abs_sub_abs_le_abs_sub _ _ |>.trans hs |>.trans
    (show (K:ℝ)*(2*(K*q)) ≤ K*(ε*N/2) by nlinarith [mul_le_mul_of_nonneg_left hb hk'.le])
    |> fun h => by unfold z at hc;linarith)

end
end SparseSurgery
end
