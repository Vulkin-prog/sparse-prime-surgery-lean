module

public import SparseSurgery.BasisData
public import SparseSurgery.Reach

/-! # Nonempty symmetric differences and shifted correlations -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {f : ℕ → ℤ} {A B : Finset ℕ} {i j : ℕ}

theorem obs_abs (hf : Signs f) (A : Finset ℕ) (n : ℕ) : |obs f A n|=1 := by
  rw [obs,Finset.abs_prod]
  apply prod_eq_one
  intro a _
  rcases hf.2.1 (n+1+a) (by omega) with h|h <;> simp [h]

theorem obs_sq (hf : Signs f) (A : Finset ℕ) (n : ℕ) : (obs f A n)^2=1 := by
  rw [← sq_abs,obs_abs hf,one_pow]

theorem shift_obs (f : ℕ → ℤ) (A : Finset ℕ) (n t : ℕ) :
    obs f A (n+t)=obs f (slide A t) n := by
  unfold obs slide
  rw [prod_image (by exact fun _ _ _ _ h => Nat.add_left_cancel h)]
  exact prod_congr rfl fun a _ => by congr 2;omega

theorem slide_ne (ha : A.Nonempty) (h : i≠j) : slide A i ≠ slide A j := by
  intro hh
  have hi : (slide A i).Nonempty := ha.image _
  have hj : (slide A j).Nonempty := ha.image _
  have hm : (slide A i).max' hi = (slide A j).max' hj := by congr 1
  unfold slide at hi hj hm
  rw [max'_image (show Monotone (i+·) from fun _ _ h => Nat.add_le_add_left h _),
    max'_image (show Monotone (j+·) from fun _ _ h => Nat.add_le_add_left h _)] at hm
  exact h (Nat.add_right_cancel hm)

/-- Repetitions cancel exactly, also for overlapping words. -/
theorem obs_mul (hf : Signs f) (A B : Finset ℕ) (n : ℕ) :
    obs f A n * obs f B n = obs f (symmDiff A B) n := by
  have he : symmDiff A B = (A ∪ B) \ (A ∩ B) := by
    ext; simp [Finset.symmDiff_def];tauto
  have hs : obs f (A ∪ B) n = obs f (symmDiff A B) n * obs f (A ∩ B) n := by
    rw [he]
    exact (prod_sdiff inter_subset_union).symm
  rw [show obs f A n * obs f B n=obs f (A ∪ B) n*obs f (A ∩ B) n from
    prod_union_inter.symm, hs,mul_assoc,← sq,obs_sq hf,mul_one]

theorem shifted_pair (hf : Signs f) (hn : Normal f) (ha : A.Nonempty) (h : i ≠ j) :
    Vanishes (fun n => obs f A (n+i)*obs f A (n+j)) := by
  simp_rw [shift_obs,obs_mul hf]
  exact hn _ (symmDiff_nonempty.mpr (slide_ne ha h))

theorem translated_sum (v : ℕ → ℝ) (hv : ∀ n, |v n|≤1) (k N : ℕ) :
    |(∑ n ∈ range N, v n) - ∑ n ∈ range N, v (n+k)| ≤ 2*(k:ℝ) := by
  have hs := (sum_range_add v N k).symm.trans
    ((congrArg (fun m => ∑ n ∈ range m, v n) (add_comm N k)).trans (sum_range_add v k N))
  simp_rw [add_comm k] at hs
  rw [show (∑ n ∈ range N, v n) - ∑ n ∈ range N, v (n+k) =
    (∑ n ∈ range k,v n)-∑ n ∈ range k,v (N+n) from by linarith]
  have hw (g : ℕ → ℕ) : |∑ n ∈ range k, v (g n)| ≤ k := by
    apply (abs_sum_le_sum_abs _ _).trans
    simpa using sum_le_sum (s:=range k) (fun n _ => hv (g n))
  exact (abs_sub _ _).trans (by linarith [hw (fun n => n),hw (N+·)])

end
end SparseSurgery
end
