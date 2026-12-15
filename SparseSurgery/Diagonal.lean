module

public import SparseSurgery.BasisData
public import SparseSurgery.Cost

/-! # One output preserving all the chosen finite tests -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {X : ℕ → ℕ} {u : ℕ → ℕ → ℤ} {f : ℕ → ℤ} {ε : ℝ}

theorem fixed_at (hx : StrictMono X)
    (ha : ∀ i, ∀ n ≤ 2*X i, u (i+1) n = u i n) {m k n : ℕ} (hm : m≤k)
    (hn : n≤2*X m) : u k n=u m n := by
  induction k, hm using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (ha k n (by have := hx.monotone hk;omega)).trans ih

theorem diagonal_eq (hx : StrictMono X)
    (ha : ∀ i, ∀ n ≤ 2*X i, u (i+1) n = u i n) (i n : ℕ) (hn : n ≤ 2*X i) :
    u n n=u i n := by
  rcases le_total i n with h|h
  · exact fixed_at hx ha h hn
  exact (fixed_at hx ha h (by have : n ≤ X n := hx.id_le n;omega)).symm

theorem diagonal_signs (hx : StrictMono X)
    (ha : ∀ i, ∀ n ≤ 2*X i, u (i+1) n = u i n) (hu : ∀ i, Signs (u i)) :
    Signs (fun n => u n n) := by
  refine ⟨(hu 0).1,fun n hn => (hu n).2.1 _ hn,?_⟩
  intro a b
  let i := a+b+a*b
  have hi : i ≤ X i := hx.id_le i
  dsimp only
  unfold i at hi
  rw [diagonal_eq hx ha i (a*b) (by unfold i;omega),
    diagonal_eq hx ha i a (by unfold i;omega),diagonal_eq hx ha i b (by unfold i;omega),
    (hu i).2.2]

theorem diagonal_cost (hx : StrictMono X)
    (ha : ∀ i, ∀ n ≤ 2*X i, u (i+1) n = u i n)
    (he : 0<ε) (hb : ∀ i, Budget (u i) (u (i+1)) (ε/2^(i+2))) :
    Budget (u 0) (fun n => u n n) (ε/2) := by
  have h (k) : Budget (u 0) (u k) (ε/2-ε/2^(k+1)) := by
    induction k with
    | zero => exact budget_refl _ (by norm_num)
    | succ i ih =>
      rw [show ε/2-ε/2^(i.succ+1)=ε/2-ε/2^(i+1)+ε/2^(i+2) by
        simp only [Nat.succ_eq_add_one,pow_add];ring]
      exact triangle ih (hb i)
  intro P
  obtain ⟨k,hk⟩ := P.exists_nat_subset_range
  rw [price_eq]
  have heq : (∑ p ∈ P, charge (u 0) (fun n => u n n) p) =
      price (u 0) (u k) P := by
    rw [price_eq]
    refine sum_congr rfl fun p hp => ?_
    have hp' := mem_range.mp (hk hp)
    unfold charge
    dsimp only
    simp only [diagonal_eq hx ha k p (by have : k ≤ X k := hx.id_le k;omega)]
  rw [heq]
  exact (h k P).trans (sub_le_self _ (by positivity))

/-- Arbitrarily late local tests can be met along one sequence, with one summable change. -/
theorem diagonal {D : Set ℕ} {A : ℕ → (ℕ → ℤ) → Prop} (hl : Local A) (hr : Reachable D A)
    (hf : Signs f) (T : ℕ) (he : 0<ε) (B : ℕ → ℕ) :
    ∃ g : ℕ → ℤ, Signs g ∧ Budget f g (ε/2) ∧ (∀ n≤T, g n=f n) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ ∀ i, X i ∈ D ∧ B i < X i ∧ A (X i) g := by
  let S := {v : ℕ × (ℕ → ℤ) // Signs v.2}
  have step (i : ℕ) (a : S) : ∃ b : S, b.val.1 ∈ D ∧
      max (B i) (2*a.val.1)<b.val.1 ∧ Budget a.val.2 b.val.2 (ε/2^(i+2)) ∧
      (∀ n ≤ 2*a.val.1, b.val.2 n=a.val.2 n) ∧ A b.val.1 b.val.2 := by
    obtain ⟨N,hN,hb,g,hg,hc,ha,ht⟩ := hr _ a.property (max (B i) (2*a.val.1)) (ε/2^(i+2))
      (by positivity)
    exact ⟨⟨(N,g),hg⟩,hN,hb,hc,fun n hn => ha n (le_max_of_le_right hn),ht⟩
  choose F hF using step
  let v : ℕ → S := Nat.rec ⟨(T,f),hf⟩ F
  let X := fun i => (v i).val.1
  let u := fun i => (v i).val.2
  have hv (i : ℕ) : X (i+1) ∈ D ∧ max (B i) (2*X i)<X (i+1) ∧
      Budget (u i) (u (i+1)) (ε/2^(i+2)) ∧
      (∀ n ≤ 2*X i, u (i+1) n=u i n) ∧ A (X (i+1)) (u (i+1)) := hF i (v i)
  have hx : StrictMono X := strictMono_nat_of_lt_succ (fun i => by have := (hv i).2.1;omega)
  have ha := fun i => (hv i).2.2.2.1
  refine ⟨fun n => u n n,diagonal_signs hx ha (fun i => (v i).property),
    diagonal_cost hx ha he (fun i => (hv i).2.2.1),?_,fun i => X (i+1),
    hx.comp (strictMono_nat_of_lt_succ (fun i => Nat.lt_succ_self (i+1))),?_⟩
  · exact fun n hn => diagonal_eq hx ha 0 n (by change n≤2*T;omega)
  intro i
  exact ⟨(hv i).1,(lt_of_le_of_lt (le_max_left _ _) (hv i).2.1),
    hl _ _ _ (diagonal_eq hx ha (i+1)) (hv i).2.2.2.2⟩

end
end SparseSurgery
end
