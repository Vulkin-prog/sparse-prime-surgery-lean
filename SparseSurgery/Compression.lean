module

public import SparseSurgery.BasisData
public import SparseSurgery.Surgery

/-! # Large columns are letters, small columns are labelled by primes -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace SparseSurgery
public section


variable {n b k : ℕ} {E : Finset ℕ}

theorem ball_card {ι : Type} (I : Finset ι) (k : ℕ) : #(ball I k) = volume (#I) k := by
  have hd : (↑(range (k+1)) : Set ℕ).PairwiseDisjoint (fun i => I.powersetCard i) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun s h h' => hij
      ((mem_powersetCard.mp h).2.symm.trans (mem_powersetCard.mp h').2)
  have hb : ball I k = (range (k+1)).biUnion fun i => I.powersetCard i := by
    ext
    simp [ball,mem_powersetCard,and_comm]
  rw [hb,card_biUnion hd,volume]
  exact sum_congr rfl fun i _ => card_powersetCard _ _

theorem factor_witness {i : ℕ} (h : factor n i E≠1) : ∃ p ∈ E, p∣n+i := by
  obtain ⟨p,hp,he⟩ := exists_ne_one_of_prod_ne_one h
  exact ⟨p,hp,not_not.mp (fun h => he (by rw [Nat.factorization_eq_zero_of_not_dvd h,pow_zero]))⟩

/-- Any family of large prime columns can affect at most that many letters. -/
theorem letter_count (n b : ℕ) (h : ∀ p ∈ E,b≤p) : #(action n b E) ≤ #E := by
  have ht (i) (hi : i∈action n b E) := factor_witness (mem_filter.mp hi).2
  choose! p hp hd using ht
  apply card_le_card_of_injOn p hp
  intro i hi j hj he
  exact private_site (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1)
    (h _ (hp i hi)) (hd i hi) (he.symm ▸ hd j hj)

theorem factor_value (n i : ℕ) (E : Finset ℕ) :
    factor n i E=1 ∨ factor n i E= -1 := by
  rw [factor,prod_pow_eq_pow_sum]
  rcases Nat.even_or_odd (∑ p ∈ E, (n+i).factorization p) with h|h
  · exact Or.inl h.neg_one_pow
  exact Or.inr h.neg_one_pow

theorem decode_action (n b : ℕ) {S : Finset ℕ} (hs : S⊆E) :
    decode n b ((action n b (E \ S)).disjSum S) = action n b E := by
  ext i
  simp only [decode,mem_filter,toLeft_disjSum,toRight_disjSum]
  conv_rhs => rw [action,mem_filter]
  refine and_congr_right fun hi => ?_
  have hv : (if i ∈ action n b (E \ S) then (-1:ℤ) else 1) = factor n i (E \ S) := by
    rcases factor_value n i (E \ S) with h|h <;> simp [action,hi,h]
  rw [hv]
  unfold factor
  rw [prod_sdiff hs]

/-- No union bound over global prime names is needed. -/
theorem compression (n b k : ℕ) : actions n b k ⊆ codes n b k := by
  intro t h
  obtain ⟨_,E,hp,hk,rfl⟩ := mem_filter.mp h
  let S := E∩b.primesLE
  have hs : S ⊆ E := inter_subset_left
  have hh : ∀ p ∈ E \ S,b≤p := by
    intro p h
    obtain ⟨h,hh⟩ := mem_sdiff.mp h
    exact le_of_not_gt fun he => hh (mem_inter.mpr ⟨h,Nat.mem_primesLE.mpr ⟨he.le,hp p h⟩⟩)
  refine mem_image.mpr ⟨(action n b (E \ S)).disjSum S,?_,decode_action _ _ hs⟩
  apply mem_filter.mpr
  refine ⟨mem_powerset.mpr (disjSum_mono (filter_subset _ _) inter_subset_right),?_⟩
  rw [card_disjSum]
  have := letter_count n b hh
  have := card_sdiff_add_card_eq_card hs
  omega

theorem code_count (n b k : ℕ) : #(codes n b k) ≤ volume (b+#b.primesLE) k := by
  apply card_image_le.trans
  rw [ball_card,card_disjSum,card_range]

/-- The local transformation count in Lemma 7.2. -/
theorem actions_count (n b k : ℕ) : #(actions n b k) ≤ volume (b+#b.primesLE) k :=
  (card_le_card (compression n b k)).trans (code_count n b k)

end
end SparseSurgery
end
