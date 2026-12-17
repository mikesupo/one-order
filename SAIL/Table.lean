import SAIL.Orders

/- S.A.I.L. | Michael S. Moniz
   Sparse 0/1 dynamic program. At each rounded price keep one subset
   with maximum resource. Recomputing this table per cut is unnecessary. -/
open Finset
namespace SAIL
noncomputable section

def bucket (T : Finset Jobs) (f : ℕ → ℝ) (v : ℝ) := T.filter fun E => mass f E = v

def pick (T : Finset Jobs) (f a : ℕ → ℝ) (v : ℝ) : Jobs :=
  if h : (bucket T f v).Nonempty then Classical.choose (exists_max_image _ (mass a) h)
  else ∅

def trim (T : Finset Jobs) (f a : ℕ → ℝ) :=
  (T.image (mass f)).image (pick T f a)

theorem pick_spec (T : Finset Jobs) (f a : ℕ → ℝ) {E : Jobs} (he : E ∈ T) :
    pick T f a (mass f E) ∈ T ∧ mass f (pick T f a (mass f E)) = mass f E ∧
    mass a E ≤ mass a (pick T f a (mass f E)) := by
  have mem : E ∈ bucket T f (mass f E) := mem_filter.mpr ⟨he,rfl⟩
  have ne : (bucket T f (mass f E)).Nonempty := ⟨E,mem⟩
  unfold pick
  rw [dif_pos ne]
  have h := Classical.choose_spec (exists_max_image _ (mass a) ne)
  exact ⟨(mem_filter.mp h.1).1,(mem_filter.mp h.1).2,h.2 E mem⟩

theorem trim_sub (T : Finset Jobs) (f a : ℕ → ℝ) : trim T f a ⊆ T := by
  intro S h
  obtain ⟨v,hv,rfl⟩ := mem_image.mp h
  obtain ⟨E,he,rfl⟩ := mem_image.mp hv
  exact (pick_spec T f a he).1

theorem survive (T : Finset Jobs) (f a : ℕ → ℝ) {E : Jobs} (he : E ∈ T) :
    ∃ S ∈ trim T f a, mass f S = mass f E ∧ mass a E ≤ mass a S :=
  ⟨_,mem_image_of_mem _ (mem_image_of_mem _ he),(pick_spec T f a he).2⟩

def expand (j : ℕ) (T : Finset Jobs) := T ∪ T.image (insert j)

def table (f a : ℕ → ℝ) : List ℕ → Finset Jobs
  | [] => {∅}
  | j :: js => trim (expand j (table f a js)) f a

structure Represents (T : Finset Jobs) (f a : ℕ → ℝ) (U : Jobs) : Prop where
  sub : ∀ S ∈ T, S ⊆ U
  best : ∀ E ⊆ U, ∃ S ∈ T, mass f S = mass f E ∧ mass a E ≤ mass a S

theorem table_correct (f a : ℕ → ℝ) (js : List ℕ) (nd : js.Nodup) :
    Represents (table f a js) f a js.toFinset := by
  induction js with
  | nil =>
    simp only [table, List.toFinset_nil]
    constructor
    · intro S h; rw [mem_singleton.mp h]
    · intro E h
      have : E = ∅ := subset_empty.mp h
      subst E
      exact ⟨∅,mem_singleton_self _,rfl,le_rfl⟩
  | cons j js ih =>
    rw [List.nodup_cons] at nd
    have h := ih nd.2
    have hj : j ∉ js.toFinset := by simpa using nd.1
    rw [table,List.toFinset_cons]
    constructor
    · intro S hs
      have h1 := trim_sub _ f a hs
      rcases mem_union.mp h1 with left | right
      · exact (h.sub S left).trans (subset_insert _ _)
      · obtain ⟨E,he,rfl⟩ := mem_image.mp right
        exact insert_subset_insert j (h.sub E he)
    · intro E he
      obtain ⟨R,hr,eq,le⟩ := h.best (E.erase j) (subset_insert_iff.mp he)
      by_cases inj : j ∈ E
      · have inT : insert j R ∈ expand j (table f a js) :=
          mem_union.mpr (.inr (mem_image_of_mem _ hr))
        obtain ⟨S,hs,hf,ha⟩ := survive _ f a inT
        have hR : j ∉ R := fun hin => hj (h.sub R hr hin)
        refine ⟨S,hs,hf.trans ?_, le_trans ?_ ha⟩
        · unfold mass at eq ⊢
          rw [sum_insert hR,eq,← sum_insert (not_mem_erase j E),insert_erase inj]
        · have hplus := add_le_add (le_refl (a j)) le
          unfold mass at hplus ⊢
          rw [← sum_insert (not_mem_erase j E),insert_erase inj,← sum_insert hR] at hplus
          exact hplus
      · rw [erase_eq_of_not_mem inj] at eq le
        have inT : R ∈ expand j (table f a js) := mem_union.mpr (.inl hr)
        obtain ⟨S,hs,hf,ha⟩ := survive _ f a inT
        exact ⟨S,hs,hf.trans eq,le.trans ha⟩

end
end SAIL

#print axioms SAIL.pick_spec
#print axioms SAIL.trim_sub
#print axioms SAIL.survive
#print axioms SAIL.table_correct
