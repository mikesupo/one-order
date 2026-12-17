import SAIL.Groups
/- S.A.I.L. / Michael S. Moniz / finite-job bound.
   The exchange uses actual job weights. T is the portion of Y outside P.
   t denotes an absolute price width, ultimately delta times x. -/
open Finset
namespace SAIL.J3
noncomputable section
abbrev SetJ := Finset ℕ

variable {w a : ℕ → ℝ} {P Y A T : SetJ} {x y t : ℝ}

theorem difference (f : ℕ → ℝ) {S U : SetJ} (hs : S ⊆ U) :
    mass f (U \ S) + mass f S = mass f U := sum_sdiff hs

theorem disjoint_cost (f : ℕ → ℝ) {S U : SetJ} (hd : Disjoint S U) :
    mass f (S ∪ U) = mass f S + mass f U := sum_union hd

theorem small_chunk (w : ℕ → ℝ) (s : SetJ) (p : ℝ) (hp : 0 < p)
    (h : p ≤ mass w s) (tiny : ∀ j ∈ s, w j < p) :
    ∃ R ⊆ s, p ≤ mass w R ∧ mass w R < 2*p := by
  induction s using Finset.induction_on with
  | empty => simp [mass] at h; linarith
  | @insert j s hj ih =>
    by_cases enough : p ≤ mass w s
    · obtain ⟨R,hR,h1,h2⟩ := ih enough (fun i hi => tiny i (mem_insert_of_mem hi))
      exact ⟨R,hR.trans (subset_insert _ _),h1,h2⟩
    · refine ⟨_,Subset.rfl,h,?_⟩
      have eq : mass w (insert j s) = w j + mass w s := sum_insert hj
      linarith [tiny j (mem_insert_self j s)]

-- A finite search can test all singletons and all increasing-price prefixes.
-- For comparison, the unrestricted relation below meets the same interface.
structure Cuts (w : ℕ → ℝ) where
  take : SetJ → SetJ → Prop
  single : ∀ T j, j ∈ T → take T {j}
  chunk : ∀ T p, 0 < p → p ≤ mass w (T.filter fun i => w i < p) →
    ∃ R ⊆ T, take T R ∧ p ≤ mass w R ∧ mass w R < 2*p

def allCuts (w : ℕ → ℝ) : Cuts w where
  take := fun _ _ => True
  single := fun _ _ _ => trivial
  chunk := by
    intro T p hp h
    obtain ⟨R,hr,h1,h2⟩ := small_chunk w _ p hp h (fun i hi => (mem_filter.mp hi).2)
    exact ⟨R,hr.trans (filter_subset _ _),trivial,h1,h2⟩

def Near (x y t p : ℝ) : Prop :=
  (x-28*t ≤ p ∧ p ≤ x) ∨ (y-40*t ≤ p ∧ p ≤ y)

-- With no nearby price, we can either set aside a moderate chunk,
-- or set aside one of two jobs whose weights both exceed x.
theorem partition_price (C : Cuts w) (hw : ∀ j, 0 ≤ w j) (ht : 0 < t) (hx : 68*t ≤ x)
    (hy : 2*x+48*t ≤ y) (large : y-20*t < mass w T) (cap : mass w T ≤ y)
    (far : ∀ j ∈ T, ¬Near x y t (w j)) :
    (∃ R ⊆ T, C.take T R ∧ 20*t ≤ mass w R ∧ mass w R ≤ x-28*t) ∨
    (∃ j ∈ T, x < w j ∧ 2*w j ≤ y) := by
  by_cases mid : ∃ j ∈ T, 20*t ≤ w j ∧ w j ≤ x-28*t
  · obtain ⟨j,hj,h1,h2⟩ := mid
    exact Or.inl ⟨{j},singleton_subset_iff.mpr hj,C.single T j hj,by simpa [mass],by simpa [mass]⟩
  let s := T.filter fun i => w i < 20*t
  by_cases enough : 20*t ≤ mass w s
  · obtain ⟨R,hr,hc,h1,h2⟩ := C.chunk T _ (by linarith) enough
    exact Or.inl ⟨R,hr,hc,h1,by linarith⟩
  right
  let B := T \ s
  have split : mass w B + mass w s = mass w T := difference w (filter_subset _ _)
  have spec : ∀ j ∈ B, x < w j ∧ w j < y-40*t := by
    intro j hj
    obtain ⟨hin,hout⟩ := mem_sdiff.mp hj
    have lo : 20*t ≤ w j := le_of_not_gt (fun hh => hout (mem_filter.mpr ⟨hin,hh⟩))
    have high : x-28*t < w j := lt_of_not_ge (fun le => mid ⟨j,hin,lo,le⟩)
    have up := (single_le_sum (f := w) (fun i _ => hw i) hin).trans cap
    exact ⟨lt_of_not_ge (fun le => far j hin (.inl ⟨high.le,le⟩)),
      lt_of_not_ge (fun le => far j hin (.inr ⟨le,up⟩))⟩
  have ne : B.Nonempty := by
    by_contra no
    have e : mass w B = 0 := by simp [mass,not_nonempty_iff_eq_empty.mp no]
    linarith
  obtain ⟨j,hj,hmin⟩ := exists_min_image B w ne
  have more : ∃ i ∈ B, i ≠ j := by
    by_contra no
    have eq : B = {j} := Subset.antisymm (fun i hi =>
      mem_singleton.mpr (by by_contra h; exact no ⟨i,hi,h⟩)) (singleton_subset_iff.mpr hj)
    have h : mass w B = w j := by simp [mass,eq]
    linarith [(spec j hj).2]
  obtain ⟨i,hi,neij⟩ := more
  have sub : {i,j} ⊆ T := insert_subset (sdiff_subset hi) (singleton_subset_iff.mpr (sdiff_subset hj))
  have lim := (mass_mono hw sub).trans cap
  simp [mass,neij] at lim
  exact ⟨j,sdiff_subset hj,(spec j hj).1,by linarith [hmin i hi]⟩

-- Either finish Y directly, take part of Y to attain A then finish Y,
-- or combine A with one more job to dominate Y in a single augmentation.
def Escape (w a : ℕ → ℝ) (C : Cuts w) (P A Y : SetJ) (b : ℝ) : Prop :=
  mass w (Y \ P) ≤ b ∨
  (∃ R ⊆ Y \ P, C.take (Y \ P) R ∧ mass w ((Y \ P) \ R) ≤ b ∧
    mass a A ≤ mass a (P ∪ ((Y \ P) \ R))) ∨
  (∃ j ∈ Y \ P, mass w A + w j ≤ b ∧ mass a Y ≤ mass a (insert j (P ∪ A)))

theorem split_escape (C : Cuts w) (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j)
    (ht : 0 < t) (hx : 68*t ≤ x) (hy : 2*x+48*t ≤ y)
    (pa : mass w A ≤ x) (py : mass w Y ≤ y) (ay : mass a A ≤ mass a Y)
    (covers : ∀ E ⊆ Y, mass w E ≤ x-8*t → mass a E ≤ mass a P)
    (far : ∀ j ∈ Y \ P, ¬Near x y t (w j)) :
    Escape w a C P A Y (y-20*t) := by
  let T := Y \ P
  have sub : T ⊆ Y := sdiff_subset
  by_cases full : mass w T ≤ y-20*t
  · exact Or.inl full
  have big := lt_of_not_ge full
  have dis : ∀ S ⊆ T, Disjoint P S := by
    intro S hs
    exact disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hs hj)).2 hi
  have subY : Y ⊆ P ∪ T := by
    intro j hj
    by_cases h : j ∈ P
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hj,h⟩)
  rcases partition_price C hw ht hx hy big ((mass_mono hw sub).trans py) far with h | h
  · obtain ⟨R,hr,hc,hlo,hhi⟩ := h
    have st : T \ R ⊆ T := sdiff_subset
    have sw := difference w hr
    have c : mass w (Y \ (T \ R)) ≤ x-8*t := by
      linarith [difference w (st.trans sub)]
    have v := covers _ sdiff_subset c
    refine Or.inr (Or.inl ⟨R,hr,hc,by linarith [mass_mono hw sub],?_⟩)
    rw [disjoint_cost a (dis _ st)]
    linarith [difference a (st.trans sub)]
  · obtain ⟨j,hj,h1,h2⟩ := h
    have wt : mass w (T.erase j) + w j = mass w T := sum_erase_add T w hj
    have atj : mass a (T.erase j) + a j = mass a T := sum_erase_add T a hj
    by_cases hit : mass a A ≤ mass a (P ∪ T.erase j)
    · have eq : T \ {j} = T.erase j := by ext i; simp [and_comm]
      refine Or.inr (Or.inl ⟨{j},singleton_subset_iff.mpr hj,C.single T j hj,?_,?_⟩)
      · change mass w (T \ {j}) ≤ _
        rw [eq]
        linarith [mass_mono hw sub]
      · rwa [← eq] at hit
    have nj : j ∉ P ∪ A := by
      rw [mem_union]
      exact fun h => h.elim (mem_sdiff.mp hj).2 (fun ht' =>
        (not_lt_of_ge ((single_le_sum (f := w) (fun i _ => hw i) ht').trans pa)) h1)
    refine Or.inr (Or.inr ⟨j,hj,by linarith,?_⟩)
    have eq : mass a (insert j (P ∪ A)) = a j + mass a (P ∪ A) := sum_insert nj
    rw [disjoint_cost a (dis _ (erase_subset j T))] at hit
    linarith [mass_mono ha subY,disjoint_cost a (dis T Subset.rfl),
      mass_mono ha (show A ⊆ P ∪ A from subset_union_right)]

end
end SAIL.J3
#print axioms SAIL.J3.difference
#print axioms SAIL.J3.disjoint_cost
#print axioms SAIL.J3.small_chunk
#print axioms SAIL.J3.partition_price
#print axioms SAIL.J3.split_escape
