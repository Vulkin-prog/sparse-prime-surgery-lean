module

public import SparseSurgery.BasisData
public import SparseSurgery.Cell

/-! # Forward reservation, reverse repair -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {D N m k b : ℕ} {Y : ℝ} {f g w : ℕ → ℤ} {F Q E : Finset ℕ}

theorem preserve (h : Witness (F ∪ Q) b D m w g) (he : E⊆Q) :
    Witness F b D m w (flip E g) := by
  obtain ⟨a,ha,hb,hg,hh⟩ := h
  refine ⟨a,ha,hb,fun j hj => ?_,fun p hp => hh p (mem_union_left _ hp)⟩
  exact (flip_away (fun p hp => hh p (mem_union_right _ (he hp)) j hj)).trans (hg j hj)

theorem loss_mono (N D m : ℕ) (hy : 0<Y) {a b : ℕ} (hab : a≤b) :
    loss N D m a Y ≤ loss N D m b Y := by
  unfold loss
  gcongr

/-- Only the chosen pivots of earlier cells need to be reserved. The cells may overlap. -/
theorem triangular {ι : Type} (hf : Signs f) (I : Finset ι) (x : ι→ℕ) (w : ι→ℕ→ℤ)
    (hcell : ∀ i ∈ I, 0<x i ∧ x i+D≤2*N+1)
    (hw : ∀ i ∈ I, ∀ j<m, w i j=1 ∨ w i j= -1)
    (hm : m ≤ D) (hy : m<Y) (hl : loss N D m k Y < (D:ℝ)-m+1)
    (hF : ∀ p : ℕ, p∈F → Y<p) (hb : #F+#I*m ≤ k+m) :
    ∃ g E, Signs g ∧ Supported f g E ∧ (∀ p∈E, p.Prime ∧ Y<p) ∧ #E ≤ #I*m ∧
      ∀ i ∈ I, Witness F (x i) D m (w i) g := by
  induction I using Finset.induction_on generalizing F with
  | empty => exact ⟨f,∅,hf,fun _ _ _ => rfl,by simp,by simp,by simp⟩
  | @insert i I hi ih =>
    rw [card_insert_of_notMem hi,add_mul,one_mul] at hb ⊢
    have hy' : 0<Y := lt_of_le_of_lt (Nat.cast_nonneg _) hy
    obtain ⟨h₁,h₂⟩ := hcell i (mem_insert_self _ _)
    obtain ⟨a,ha,ha',hav,havoid⟩ := place h₁ h₂ hm hy' hF
      ((loss_mono N D m hy' (show #F ≤ k by omega)).trans_lt hl)
    unfold available at hav
    choose! p hp using hav
    let Q := (range m).image p
    have hQ : ∀ t : ℕ, t∈Q → Y<t := by
      intro t h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact (hp j (mem_range.mp hj)).2.2
    have hF' : ∀ t : ℕ, t∈F ∪ Q → Y<t :=
      fun t h => (mem_union.mp h).elim (hF t) (hQ t)
    have hcard : #(F ∪ Q)+#I*m ≤ k+m := by
      have hu : #Q≤m := card_image_le.trans (card_range m).le
      have := card_union_le F Q
      omega
    obtain ⟨g,E,hg,hs,hE,hc,hwit⟩ := ih
      (fun l h => hcell l (mem_insert_of_mem h)) (fun l h => hw l (mem_insert_of_mem h))
      hF' hcard
    have hsep (l) (hl : l ∈ range m) (j) (hj : j ∈ range m) (h : p j∣a+l) : j=l := by
      have hq := hp j (mem_range.mp hj)
      exact private_site (mem_range.mp hj) (mem_range.mp hl)
        (Nat.cast_le.mp (hy.trans hq.2.2).le) (Nat.dvd_of_mem_primeFactors hq.1) h
    let R := (errors (range m) (a+·) (w i) g).image p
    have hr : R⊆Q := image_mono p (filter_subset _ _)
    have hh : #R ≤ m := card_image_le.trans ((card_filter_le _ _).trans (card_range m).le)
    have hc' : #(E ∪ R) ≤ #I*m+m := (card_union_le _ _).trans (Nat.add_le_add hc hh)
    have hr' : ∀ t∈R, t.Prime ∧ Y<t := by
      intro t h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp (hr h)
      have h' := hp j (mem_range.mp hj)
      exact ⟨(Nat.mem_primeFactors.mp h'.1).1,h'.2.2⟩
    refine ⟨flip R g,E ∪ R,flip_signs hg _,?_,fun t h => (mem_union.mp h).elim
      (hE t) (hr' t),hc',?_⟩
    · intro t ht h
      simp only [mem_union,not_or] at h
      rw [flip_prime ht,ite_eq_right h.2,hs _ ht h.1]
    intro l hl
    rcases mem_insert.mp hl with rfl|h
    · refine ⟨a,ha,ha',fun j hj => ?_,havoid⟩
      exact (repair_image hg (range m) (a+·) (w l) p
        (fun t h => hw l (mem_insert_self _ _) t (mem_range.mp h))
        (fun t h => hp t (mem_range.mp h)) hsep j (mem_range.mpr hj))
    exact preserve (hwit l h) hr

end
end SparseSurgery
end
