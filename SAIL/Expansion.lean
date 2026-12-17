import SAIL.Rounding

/- S.A.I.L. / Michael S. Moniz
   Universal order built from the jobs alone. The next price concerns a
   strict increase in covered demand, not a prespecified delivery level. -/
open Finset
namespace SAIL
noncomputable section

def pool (U : Jobs) (w a : ℕ → ℝ) : Finset Jobs := by
  classical
  exact (menu U w a (8 * scale U.card)).filter fun S => S ⊆ U

theorem pool_rep (U : Jobs) (w a : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    {E : Jobs} (hE : E ⊆ U) :
    ∃ S ∈ pool U w a, mass a E ≤ mass a S ∧
    8 * scale U.card * mass w S ≤ (8 * scale U.card + 1) * mass w E := by
  obtain ⟨S,hS,hs,ha,hp⟩ := dominates U w a (8 * scale U.card) hw hE
  exact ⟨S,mem_filter.mpr ⟨hS,hs⟩,ha,hp⟩

-- Any finite family of rows is allowed, regardless of table tie choices.
structure CoverFamily (U : Jobs) (w a : ℕ → ℝ) where
  rows : Finset Jobs
  inside : ∀ S ∈ rows, S ⊆ U
  rep : ∀ E, E ⊆ U → ∃ S ∈ rows, mass a E ≤ mass a S ∧
    8 * scale U.card * mass w S ≤ (8 * scale U.card + 1) * mass w E

def roundedFamily (U : Jobs) (w a : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) :
    CoverFamily U w a :=
  ⟨pool U w a, fun _ h => (mem_filter.mp h).2, fun _ h => pool_rep U w a hw h⟩

variable {U : Jobs} {w a : ℕ → ℝ}

def farther (M : CoverFamily U w a) (P : Jobs) : Finset Jobs :=
  M.rows.filter fun E => mass a P < mass a E

-- X minimizes weight among strictly improving rows. Y maximizes demand
-- among these rows within the varying cutoff. The witnesses can be tied.
def stepSpec (M : CoverFamily U w a) (t : ℕ) (P R : Jobs) : Prop :=
  ((farther M P = ∅) ∧ R = P) ∨
  ∃ X ∈ farther M P, ∃ Y ∈ farther M P, R = P ∪ Y ∧
    (∀ S ∈ farther M P, mass w X ≤ mass w S) ∧
    ((t:ℝ)+1)*mass w Y ≤ (2*(t:ℝ)+3)*mass w X ∧
    ∀ S ∈ farther M P, ((t:ℝ)+1)*mass w S ≤ (2*(t:ℝ)+3)*mass w X →
      mass a S ≤ mass a Y

theorem step_exists (M : CoverFamily U w a) (hw : ∀ j, 0 ≤ w j)
    (t : ℕ) (P : Jobs) : ∃ R, stepSpec M t P R := by
  by_cases h : (farther M P).Nonempty
  · obtain ⟨X,hX,hmin⟩ := exists_min_image _ (mass w) h
    let B := (farther M P).filter fun S =>
      ((t:ℝ)+1)*mass w S ≤ (2*(t:ℝ)+3)*mass w X
    have ok : X ∈ B := mem_filter.mpr ⟨hX,
      mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) t]) (mass_nn hw X)⟩
    obtain ⟨Y,hY,hmax⟩ := exists_max_image B (mass a) ⟨X,ok⟩
    obtain ⟨hy,hbud⟩ := mem_filter.mp hY
    exact ⟨P ∪ Y, Or.inr ⟨X,hX,Y,hy,rfl,hmin,hbud,
      fun S hs hb => hmax S (mem_filter.mpr ⟨hs,hb⟩)⟩⟩
  · exact ⟨P, Or.inl ⟨not_nonempty_iff_eq_empty.mp h,rfl⟩⟩

def chain (M : CoverFamily U w a) (hw : ∀ j, 0 ≤ w j) : ℕ → Jobs
  | 0 => ∅
  | i+1 => Classical.choose (step_exists M hw (i+1) (chain M hw i))

-- Correctness is proved for every trace satisfying the two extremum rules.
def follows (M : CoverFamily U w a) (P : ℕ → Jobs) : Prop :=
  P 0 = ∅ ∧ ∀ i, stepSpec M (i+1) (P i) (P (i+1))

theorem chain_ok (M : CoverFamily U w a) (hw : ∀ j, 0 ≤ w j) :
    follows M (chain M hw) := by
  refine ⟨rfl, fun i => ?_⟩
  rw [chain]
  exact Classical.choose_spec (step_exists M hw (i+1) (chain M hw i))

variable {M : CoverFamily U w a} {P : ℕ → Jobs}

theorem expansion_mono (h : follows M P) : Monotone P := by
  apply monotone_nat_of_le_succ
  intro i
  rcases h.2 i with ⟨_,he⟩ | ⟨_,_,_,_,he,_⟩
  · exact he.ge
  · rw [he]
    exact subset_union_left

theorem expansion_inside (h : follows M P) (i : ℕ) : P i ⊆ U := by
  induction i with
  | zero => rw [h.1]; exact empty_subset _
  | succ i ih =>
    rcases h.2 i with ⟨_,he⟩ | ⟨_,_,Y,hy,he,_⟩
    · rw [he]; exact ih
    · rw [he]
      exact union_subset ih (M.inside Y (mem_filter.mp hy).1)

theorem pay_eight (T Q z x m : ℝ) (ht : 1 ≤ T) (hq : T ≤ Q)
    (hm : 0 ≤ m) (hx : 0 ≤ x) (hz : T*z ≤ (4*T-1)*x)
    (hc : 8*Q*x ≤ (8*Q+1)*m) : 2*Q*z ≤ (8*Q-1)*m := by
  have hT : 0 < T := by linarith
  have hQ : 0 < Q := by linarith
  have up : Q*z ≤ (4*Q-1)*x := by
    apply le_of_mul_le_mul_left _ hT
    linarith only [mul_le_mul_of_nonneg_left hz hQ.le,
      mul_le_mul_of_nonneg_right hq hx]
  apply le_of_mul_le_mul_left _ (show 0 < 4*Q by positivity)
  linarith only [mul_le_mul_of_nonneg_left up (show 0 ≤ 8*Q by positivity),
    mul_le_mul_of_nonneg_left hc (show 0 ≤ 4*Q-1 by linarith),hm]

end
end SAIL

#print axioms SAIL.pool_rep
#print axioms SAIL.step_exists
#print axioms SAIL.chain_ok
#print axioms SAIL.expansion_mono
#print axioms SAIL.expansion_inside
#print axioms SAIL.pay_eight
