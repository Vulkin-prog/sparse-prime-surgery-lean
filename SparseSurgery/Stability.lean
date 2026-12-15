module

public import SparseSurgery.BasisData
public import SparseSurgery.Mismatch

/-! # Normality survives all summable prime changes -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {f g : ℕ → ℤ}

theorem stable (hf : Signs f) (hg : Signs g) {M : ℝ} (hm : Budget f g M)
    (hn : Normal f) : Normal g := by
  intro A ha ε he
  have hp : (0:ℝ)<#A := Nat.cast_pos.mpr (card_pos.mpr ha)
  let δ := ε/(8*(#A:ℝ))
  have hd : 0<δ := by unfold δ;positivity
  obtain ⟨E,hE,r,hm⟩ := small_mismatch hf hg hm hd
  have hq : 0 < ∏ p ∈ E,p^r := prod_pos fun p h => pow_pos (hE p h).pos _
  have hu := periodic hf hn ha hq (fun n => (mask_unit E A r n).le)
    (mask_periodic hE r A) (ε/2) (by positivity)
  let B := A.max' ha
  filter_upwards [hu,eventually_ge_atTop B] with N hN hb
  have ht := approximate_words hf hg E A r N B (fun a h => le_max' A a h)
  have hd' := mul_le_mul_of_nonneg_left (hm (N+B)) (show 0 ≤ 2*(#A:ℝ) by positivity)
  have hh : 2*(#A:ℝ)*(((N+B:ℕ):ℝ)*δ) ≤ ε/2*N := by
    unfold δ
    push_cast
    field_simp
    nlinarith [show (B:ℝ)≤N by exact_mod_cast hb]
  have h := (abs_sub_abs_le_abs_sub _ _).trans (ht.trans (hd'.trans hh))
  linarith

/-- Theorem 2.1, with no probabilistic independence assumption. -/
theorem stability (hf : Signs f) (hg : Signs g) (h : Summable (charge f g)) :
    Normal f ↔ Normal g := by
  obtain ⟨M,hm⟩ := (budget_iff f g).mpr h
  exact ⟨stable hf hg hm,stable hg hf (budget_symm hm)⟩

/-- The strengthened word theorem allows any prescribed cofinal set of scales. -/
theorem long_words (hf : Signs f) {D : Set ℕ} {m : ℕ → ℕ} {w : ℕ → ℕ → ℤ}
    (ha : ∃ᶠ N : ℕ in atTop, N ∈ D ∧ m N ≤ lengthAt (log N) ∧
      ∀ j<m N, w N j=1 ∨ w N j= -1)
    (T : ℕ) {ε : ℝ} (he : 0<ε) (B : ℕ → ℕ) :
    ∃ g : ℕ → ℤ, Signs g ∧ Summable (charge f g) ∧ (∑' p, charge f g p)<ε ∧
      (Normal f ↔ Normal g) ∧ (∀ n≤T, g n=f n) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ ∀ i, X i ∈ D ∧ B i < X i ∧ occurs m w (X i) g := by
  obtain ⟨g,hg,hc,hT,hx⟩ := diagonal (occurs_local m w) (reach ha) hf T he B
  obtain ⟨hs,hc'⟩ := full_cost hc
  exact ⟨g,hg,hs,hc'.trans_lt (by linarith),stability hf hg hs,hT,hx⟩

/-- Theorem 2.4 at every fixed multiple of the original scale. -/
theorem prescribed (hf : Signs f) (m : ℕ → ℕ) (w : ℕ → ℕ → ℤ) {C : ℝ} (hc : 0<C)
    (ha : ∀ᶠ N : ℕ in atTop, (m N:ℝ) ≤ C*published N ∧ ∀ j<m N, w N j=1 ∨ w N j= -1)
    (T : ℕ) {ε : ℝ} (he : 0<ε) (B : ℕ → ℕ) :
    ∃ g : ℕ → ℤ, Signs g ∧ Summable (charge f g) ∧ (∑' p, charge f g p)<ε ∧
      (Normal f ↔ Normal g) ∧ (∀ n≤T, g n=f n) ∧
      ∃ X : ℕ → ℕ, StrictMono X ∧ ∀ i, (∃ j : ℕ, X i = 2^j) ∧ B i < X i ∧ occurs m w (X i) g := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  apply long_words hf (D:={N | ∃ j : ℕ, N=2^j}) _ T he B
  have hd : ∃ᶠ N : ℕ in atTop, ∃ j : ℕ, N=2^j :=
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ)<2 by decide)).frequently
      (Eventually.of_forall fun j => ⟨j,rfl⟩).frequently
  apply (hd.and_eventually (ha.and (ht.eventually (beats_fixed C)))).mono
  rintro N ⟨hh,⟨hb,hw⟩,hx⟩
  exact ⟨hh,Nat.cast_le.mp (hb.trans ((mul_le_mul_of_nonneg_left
    (Nat.floor_le (exp_pos _).le) hc.le).trans hx)),hw⟩

end
end SparseSurgery
end
