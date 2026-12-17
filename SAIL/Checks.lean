import SAIL.FactorFour

/- S.A.I.L. | Michael S. Moniz
   Two independent links to the paper. First, the cut-based completion
   formula is the first affordable date. Second, the number of retained
   rows is bounded polynomially at every dynamic-programming stage. -/
open Finset
namespace SAIL
noncomputable section

theorem first_affordable {L : Type} [LinearOrder L] (U : Jobs) (a b d : ℕ → ℝ)
    (q : ℕ) (r : ℕ → L) (j : ℕ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ k, 0 ≤ b k)
    (enough : mass a U ≤ stock b q) :
    ∃ s ≤ q, need U a r j ≤ stock b s ∧
      (∀ k < s, stock b k < need U a r j) ∧
      completion U a (stock b) q r d j = stock d s := by
  have ex : ∃ s, need U a r j ≤ stock b s := ⟨q,all_finished U a b q ha enough r j⟩
  let s := Nat.find ex
  have ready : need U a r j ≤ stock b s := Nat.find_spec ex
  have sq : s ≤ q := Nat.find_min' ex (all_finished U a b q ha enough r j)
  have early : ∀ k < s, stock b k < need U a r j := fun _ hk =>
    lt_of_not_ge (Nat.find_min ex hk)
  refine ⟨s,sq,ready,early,?_⟩
  have h : (range q).filter (fun k => stock b k < need U a r j) = range s := by
    apply Finset.ext
    intro k
    rw [mem_filter,mem_range,mem_range]
    exact ⟨fun h => lt_of_not_ge (fun hle => (not_lt_of_ge (ready.trans
      (stock_mono hb hle))) h.2), fun hk => ⟨hk.trans_le sq,early k hk⟩⟩
  unfold completion stock
  rw [← sum_filter]
  exact congrArg (fun T : Finset ℕ => ∑ k ∈ T, d k) h

theorem label_limit (U : Jobs) (D : ℕ) (H : ℝ) (w : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hH : 0 ≤ H) {j : ℕ} (hj : j ∈ allowed U w H) :
    ∃ v : ℕ, v ≤ (U.card+1)*D ∧ units U D H w j = (v:ℝ) := by
  let x := bucketCount U * (D:ℝ) * w j / H
  have hn : 0 ≤ x := by
    have := hw j
    unfold x bucketCount
    positivity
  have bound : x ≤ (((U.card+1)*D:ℕ):ℝ) := by
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
    rcases hH.eq_or_lt with h | h
    · simp [x,← h]; positivity
    · apply (div_le_iff₀ h).mpr
      exact mul_le_mul_of_nonneg_left (mem_filter.mp hj).2 (by unfold bucketCount; positivity)
  refine ⟨⌈x⌉.toNat,Int.toNat_le.mpr (Int.ceil_le.mpr ?_),?_⟩
  · simpa using bound
  · have eq := congrArg (fun z : ℤ => (z:ℝ)) (Int.toNat_of_nonneg (Int.ceil_nonneg hn))
    simpa only [Int.cast_natCast] using eq.symm

theorem table_width (U : Jobs) (D : ℕ) (H : ℝ) (w a : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hH : 0 ≤ H) (js : List ℕ)
    (sub : js.toFinset ⊆ allowed U w H) :
    (table (units U D H w) a js).card ≤ U.card * ((U.card+1)*D) + 1 := by
  cases js with
  | nil => simp [table]
  | cons j js =>
    let f := units U D H w
    let T := expand j (table f a js)
    let B := (U.card+1)*D
    have inc : ∀ R ∈ T, R ⊆ allowed U w H := by
      intro R hR
      have g : ∀ l : List ℕ, ∀ S ∈ table f a l, S ⊆ l.toFinset := by
        intro l
        induction l with
        | nil => intro S hs; simp [table] at hs; simp [hs]
        | cons i l ih =>
          intro S hs
          rw [table] at hs
          rw [List.toFinset_cons]
          rcases mem_union.mp (trim_sub _ f a hs) with h | h
          · exact (ih S h).trans (subset_insert _ _)
          · obtain ⟨E,he,rfl⟩ := mem_image.mp h
            exact insert_subset_insert i (ih E he)
      rw [List.toFinset_cons] at sub
      apply Subset.trans _ sub
      rcases mem_union.mp hR with h | h
      · exact (g js R h).trans (subset_insert _ _)
      · obtain ⟨E,he,rfl⟩ := mem_image.mp h
        exact insert_subset_insert j (g js E he)
    have levels : T.image (mass f) ⊆ (range (U.card * B + 1)).image (fun z : ℕ => (z:ℝ)) := by
      intro x hx
      obtain ⟨R,hr,rfl⟩ := mem_image.mp hx
      have lim : ∀ i ∈ R, ∃ v : ℕ, v ≤ B ∧ f i = (v:ℝ) :=
        fun i hi => label_limit U D H w hw hH (inc R hr hi)
      let v := fun i => if hi : i ∈ R then Classical.choose (lim i hi) else (0:ℕ)
      have spec : ∀ i ∈ R, v i ≤ B ∧ f i = (v i:ℝ) := by
        intro i hi
        simp only [v,dif_pos hi]
        exact Classical.choose_spec (lim i hi)
      apply mem_image.mpr
      refine ⟨∑ i ∈ R, v i,mem_range.mpr (Nat.lt_succ_of_le ?_),?_⟩
      · have vc := sum_le_card_nsmul R v B (fun i hi => (spec i hi).1)
        rw [smul_eq_mul] at vc
        exact vc.trans (Nat.mul_le_mul_right B (card_le_card ((inc R hr).trans (filter_subset _ _))))
      · rw [Nat.cast_sum]
        exact sum_congr rfl (fun i hi => (spec i hi).2.symm)
    change (trim T f a).card ≤ U.card * B + 1
    exact card_image_le.trans ((card_le_card levels).trans (card_image_le.trans (card_range _).le))

end
end SAIL

#print axioms SAIL.first_affordable
#print axioms SAIL.label_limit
#print axioms SAIL.table_width
