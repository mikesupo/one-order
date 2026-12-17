import SAIL.Expansion

/- Every target is covered by the same chain. The count of steps is
   bounded by job cardinality, without any input list of thresholds. -/
open Finset
namespace SAIL
noncomputable section
variable {U : Jobs} {w a : ℕ → ℝ} {M : CoverFamily U w a} {P : ℕ → Jobs}

theorem expansion_reserve (h : follows M P) (hw : ∀ j, 0 ≤ w j)
    (ha : ∀ j, 0 ≤ a j) (i : ℕ) :
    ∀ S ∈ farther M (P i), i ≤ (P i).card ∧
      ((i:ℝ)+1)*mass w (P i) ≤ (2*((i:ℝ)+1)-1)*mass w S := by
  induction i with
  | zero =>
    intro S _
    refine ⟨Nat.zero_le _, ?_⟩
    rw [h.1]
    simpa [mass] using mass_nn hw S
  | succ i ih =>
    intro S hs
    have sub := expansion_mono h (Nat.le_succ i)
    obtain ⟨hS,hsum⟩ := mem_filter.mp hs
    have prev : S ∈ farther M (P i) :=
      mem_filter.mpr ⟨hS,(mass_mono ha sub).trans_lt hsum⟩
    rcases h.2 i with ⟨hn,_⟩ | ⟨X,hx,Y,hy,he,_,hb,hm⟩
    · rw [hn] at prev
      simp at prev
    have inc : Y ⊆ P (i+1) := he.symm ▸ (show Y ⊆ P i ∪ Y from subset_union_right)
    have lt : mass a (P i) < mass a (P (i+1)) :=
      (mem_filter.mp hy).2.trans_le (mass_mono ha inc)
    have more : (P i).card < (P (i+1)).card :=
      card_lt_card ⟨sub,fun rev => not_le_of_gt lt (mass_mono ha rev)⟩
    refine ⟨by have := (ih X hx).1; omega, ?_⟩
    have bad := lt_of_not_ge (show ¬ (((i+1:ℕ):ℝ)+1)*mass w S ≤
        (2*((i+1:ℕ):ℝ)+3)*mass w X from fun yes =>
      not_le_of_gt hsum ((hm S prev yes).trans (mass_mono ha inc)))
    have un : mass w (P (i+1)) ≤ mass w (P i) + mass w Y := by
      rw [he]; exact mass_union hw _ _
    push_cast at bad hb ⊢
    have carry := carry_bound ((i:ℝ)+1) (mass w (P i)) (mass w X) (mass w Y) (mass w S)
      (by linarith [Nat.cast_nonneg (α := ℝ) i]) (mass_nn hw X) (ih X hx).2 hb bad.le
    exact (mul_le_mul_of_nonneg_left un (by positivity)).trans carry

theorem reaches_all (h : follows M P) (hw : ∀ j, 0 ≤ w j)
    (ha : ∀ j, 0 ≤ a j) : mass a U ≤ mass a (P U.card) := by
  by_contra! lt
  obtain ⟨S,hs,hle,_⟩ := M.rep U Subset.rfl
  have hf : S ∈ farther M (P U.card) := mem_filter.mpr ⟨hs,lt.trans_le hle⟩
  have eq := eq_of_subset_of_card_le (expansion_inside h U.card)
    (expansion_reserve h hw ha U.card S hf).1
  rw [eq] at lt
  exact lt_irrefl _ lt

theorem universal_cover (h : follows M P) (hw : ∀ j, 0 ≤ w j)
    (ha : ∀ j, 0 ≤ a j) (hn : 0 < U.card) {E : Jobs} (hE : E ⊆ U) :
    ∃ i ≤ U.card, mass a E ≤ mass a (P i) ∧
      2*scale U.card*mass w (P i) ≤ (8*scale U.card-1)*mass w E := by
  have lim := (mass_mono ha hE).trans (reaches_all h hw ha)
  let ok := fun i => mass a E ≤ mass a (P i)
  have found : ∃ i, ok i := ⟨U.card,lim⟩
  refine ⟨Nat.find found,Nat.find_min' found lim,Nat.find_spec found,?_⟩
  have hn' : 1 ≤ (U.card:ℝ) := by exact_mod_cast (show 1 ≤ U.card from hn)
  have hc : 1 ≤ scale U.card := by unfold scale; nlinarith
  cases he : Nat.find found with
  | zero =>
    rw [h.1,show mass w ∅ = 0 by simp [mass],mul_zero]
    exact mul_nonneg (by linarith) (mass_nn hw _)
  | succ i =>
    have hi : i+1 ≤ U.card := he ▸ Nat.find_min' found lim
    have less : mass a (P i) < mass a E :=
      lt_of_not_ge (Nat.find_min found (show i < Nat.find found by omega))
    obtain ⟨S,hs,hle,hprice⟩ := M.rep E hE
    have hf : S ∈ farther M (P i) := mem_filter.mpr ⟨hs,less.trans_le hle⟩
    rcases h.2 i with ⟨hnone,_⟩ | ⟨X,hx,Y,_,hy,hm,hb,_⟩
    · rw [hnone] at hf
      simp at hf
    have ht : 1 ≤ ((i+1:ℕ):ℝ) := by exact_mod_cast (by omega : 1 ≤ i+1)
    have hq : ((i+1:ℕ):ℝ) ≤ U.card := by exact_mod_cast hi
    have t1 : 1 ≤ scale (i+1) := by unfold scale; nlinarith
    have tq : scale (i+1) ≤ scale U.card :=
      mul_le_mul hq (by linarith) (by positivity) (by positivity)
    apply pay_eight _ _ _ (mass w X) _ t1 tq (mass_nn hw E) (mass_nn hw X)
    · have hp := (expansion_reserve h hw ha i X hx).2
      rw [hy]
      apply (mul_le_mul_of_nonneg_left (mass_union hw (P i) Y) (by linarith : 0 ≤ scale (i+1))).trans
      exact group_bound _ _ _ _ ht (by push_cast; exact hp) hb
    · exact (mul_le_mul_of_nonneg_left (hm S hf) (show 0 ≤ 8*scale U.card by linarith)).trans hprice

end
end SAIL

#print axioms SAIL.expansion_reserve
#print axioms SAIL.reaches_all
#print axioms SAIL.universal_cover
