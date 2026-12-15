module

public import SparseSurgery.BasisData
public import SparseSurgery.Weighted

/-! # A decreasing schedule of power budgets -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {X : ℕ → ℕ} {u : ℕ → ℕ → ℤ} {f g : ℕ → ℤ} {ε r s σ : ℝ}

theorem cap_relax (hs : σ≤s) (h : Cap σ f g r) : Cap s f g r := by
  intro P
  apply le_trans _ (h P)
  apply sum_le_sum
  intro p _
  unfold fee
  split
  next h => exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast h.1.one_le) (by linarith)
  exact le_rfl

theorem finite_cap (hs : 0≤s) (h : ∃ E, Supported f g E) : ∃ r, Cap s f g r := by
  obtain ⟨E,hE⟩ := h
  let Q := E.filter Nat.Prime
  have hh : Supported f g Q := fun p hp hn =>
    hE p hp fun h => hn (mem_filter.mpr ⟨h,hp⟩)
  exact ⟨_,supported_cap hh hs zero_lt_one (fun p hp => by
    exact_mod_cast (mem_filter.mp hp).2.one_lt) le_rfl⟩

theorem continued (hx : StrictMono X)
    (ha : ∀ i, ∀ n ≤ 2*X i, u (i+1) n = u i n)
    (he : 0<ε) (k : ℕ) (hk : Cap s (u 0) (u k) r)
    (hb : ∀ i≥k, Cap s (u i) (u (i+1)) (ε/2^(i+2))) :
    Cap s (u 0) (fun n => u n n) (r+ε/2) := by
  have h (j : ℕ) (hj : k≤j) :
      Cap s (u 0) (u j) (r+ε/2^(k+1)-ε/2^(j+1)) := by
    induction j,hj using Nat.le_induction with
    | base => simpa using hk
    | succ i hi ih =>
      rw [show r+ε/2^(k+1)-ε/2^(i.succ+1)=
          r+ε/2^(k+1)-ε/2^(i+1)+ε/2^(i+2) by simp only [Nat.succ_eq_add_one,pow_add];ring]
      exact cap_add ih (hb i hi)
  intro P
  obtain ⟨l,hl⟩ := P.exists_nat_subset_range
  let j := max k l
  have heq : (∑ p ∈ P,fee s (u 0) (fun n => u n n) p) = ∑ p ∈ P,fee s (u 0) (u j) p := by
    refine sum_congr rfl fun p hp => ?_
    have hp' := mem_range.mp (hl hp)
    have ht : j≤X j := hx.id_le _
    have hj : l≤j := le_max_right _ _
    simp only [fee,diagonal_eq hx ha j p (by omega)]
  rw [heq]
  have hw : ε/2^(k+1) ≤ ε/2 := by
    apply div_le_div_of_nonneg_left he.le (by norm_num)
    simpa using (pow_le_pow_right₀ (show (1:ℝ)≤2 by norm_num) (show 1≤k+1 by omega))
  exact (h j (le_max_left _ _) P).trans
    ((sub_le_self _ (by positivity)).trans (add_le_add_right hw _))

/-- A common output for all exponents eventually dominating the schedule. -/
theorem simultaneous {A : ℕ → (ℕ → ℤ) → Prop} (hl : Local A) (s : ℕ → ℝ)
    (hs : ∀ i, s i ≤ σ) (hr : ∀ i, Cheap A (s i))
    (hf : Signs f) (T : ℕ) (he : 0<ε) (B : ℕ → ℕ) :
    ∃ g : ℕ → ℤ, Signs g ∧ Cap σ f g (ε/2) ∧ (∀ n≤T, g n=f n) ∧
      (∀ τ : ℝ, 0<τ → (∀ᶠ i in atTop, s i ≤ τ) → Summable (fee τ f g)) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ ∀ i, B i < X i ∧ A (X i) g := by
  let S := {v : ℕ × (ℕ → ℤ) // Signs v.2}
  have step (i : ℕ) (a : S) : ∃ b : S, max (B i) (2*a.val.1)<b.val.1 ∧
      (∃ E, Supported a.val.2 b.val.2 E) ∧ Cap (s i) a.val.2 b.val.2 (ε/2^(i+2)) ∧
      (∀ n ≤ 2*a.val.1, b.val.2 n=a.val.2 n) ∧ A b.val.1 b.val.2 := by
    obtain ⟨N,hb,g,hg,hE,hc,ha,ht⟩ := hr i _ a.property (max (B i) (2*a.val.1)) (ε/2^(i+2))
      (by positivity)
    exact ⟨⟨(N,g),hg⟩,hb,hE,hc,fun n hn => ha n (le_max_of_le_right hn),ht⟩
  choose F hF using step
  let v : ℕ → S := Nat.rec ⟨(T,f),hf⟩ F
  let X := fun i => (v i).val.1
  let u := fun i => (v i).val.2
  have hv (i : ℕ) : max (B i) (2*X i)<X (i+1) ∧ (∃ E, Supported (u i) (u (i+1)) E) ∧
      Cap (s i) (u i) (u (i+1)) (ε/2^(i+2)) ∧
      (∀ n ≤ 2*X i, u (i+1) n=u i n) ∧ A (X (i+1)) (u (i+1)) := hF i (v i)
  have hx : StrictMono X := strictMono_nat_of_lt_succ (fun i => by have := (hv i).1;omega)
  have ha := fun i => (hv i).2.2.2.1
  have hc := continued hx ha he 0 (cap_zero (u 0) σ le_rfl)
    (fun i _ => cap_relax (hs i) (hv i).2.2.1)
  rw [zero_add] at hc
  refine ⟨fun n => u n n,diagonal_signs hx ha (fun i => (v i).property),hc,
    fun n hn => diagonal_eq hx ha 0 n (by change n≤2*T;omega),?_,fun i => X (i+1),
    hx.comp (strictMono_nat_of_lt_succ (fun i => Nat.lt_succ_self (i+1))),?_⟩
  · intro τ ht hs'
    obtain ⟨k,hk⟩ := eventually_atTop.mp hs'
    have hp (j : ℕ) : ∃ r, Cap τ (u 0) (u j) r := by
      induction j with
      | zero => exact ⟨0,cap_zero _ _ le_rfl⟩
      | succ i ih =>
        obtain ⟨r,hr'⟩ := ih
        obtain ⟨s,hh⟩ := finite_cap ht.le (hv i).2.1
        exact ⟨_,cap_add hr' hh⟩
    obtain ⟨r,hk'⟩ := hp k
    exact (cap_sum (continued hx ha he k hk'
      (fun i h => cap_relax (hk i h) (hv i).2.2.1))).1
  intro i
  exact ⟨(lt_of_le_of_lt (le_max_left _ _) (hv i).1),
    hl _ _ _ (diagonal_eq hx ha (i+1)) (hv i).2.2.2.2⟩

end
end SparseSurgery
end
