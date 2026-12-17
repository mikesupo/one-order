import SAIL.Groups
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Prod.Lex

/- S.A.I.L. | Michael S. Moniz
   A k is the amount already available after k deliveries. d k is the
   subsequent time increment. With zero processing times, job j must
   wait through this increment exactly when its inclusive prefix demand
   exceeds A k. The usual first delivery at time zero has d 0 = 0.
   Jobs have unique natural labels. Priority ties are broken by label. -/
open Finset
namespace SAIL
noncomputable section

abbrev Jobs := Finset ℕ
abbrev Rank := Lex (ℕ × ℕ)

def seen (S : ℕ → Jobs) (q j : ℕ) : Finset ℕ :=
  (range q).filter fun k => j ∈ S k

def priority (S : ℕ → Jobs) (q j : ℕ) : Rank := toLex ((seen S q j).card,j)

theorem distinct_order (S : ℕ → Jobs) (q : ℕ) : Function.Injective (priority S q) := by
  intro i j h
  exact congrArg (fun r : Rank => (ofLex r).2) h

def need {L : Type} [LinearOrder L] (U : Jobs) (a : ℕ → ℝ) (r : ℕ → L) (j : ℕ) : ℝ :=
  mass a (U.filter fun i => r i ≤ r j)

def waiting {L : Type} [LinearOrder L] (U : Jobs) (a A : ℕ → ℝ) (r : ℕ → L) (k : ℕ) : Jobs :=
  U.filter fun j => A k < need U a r j

def completion {L : Type} [LinearOrder L] (U : Jobs) (a A : ℕ → ℝ) (q : ℕ)
    (r : ℕ → L) (d : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ range q, if A k < need U a r j then d k else 0

def objective {L : Type} [LinearOrder L] (U : Jobs) (w a A : ℕ → ℝ) (q : ℕ)
    (r : ℕ → L) (d : ℕ → ℝ) : ℝ :=
  ∑ j ∈ U, w j * completion U a A q r d j

theorem cut_formula {L : Type} [LinearOrder L] (U : Jobs) (w a A : ℕ → ℝ) (q : ℕ)
    (r : ℕ → L) (d : ℕ → ℝ) :
    objective U w a A q r d = ∑ k ∈ range q, d k * mass w (waiting U a A r k) := by
  unfold objective completion mass waiting
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_filter]
  apply sum_congr rfl
  intro j _
  by_cases h : A k < need U a r j <;> simp [h, mul_comm]

theorem waiting_covers {L : Type} [LinearOrder L] (U : Jobs) (a A : ℕ → ℝ)
    (ha : ∀ j, 0 ≤ a j) (hA : ∀ k, 0 ≤ A k) (r : ℕ → L) (k : ℕ) :
    covers U a A k (waiting U a A r k) := by
  let W := waiting U a A r k
  have hW : W ⊆ U := filter_subset _ _
  have hE : mass a (U \ W) ≤ A k := by
    by_cases h : (U \ W).Nonempty
    · obtain ⟨j,hj,hmax⟩ := exists_max_image _ r h
      obtain ⟨hju,hjn⟩ := mem_sdiff.mp hj
      have hn : need U a r j ≤ A k := le_of_not_gt (fun ht => hjn (mem_filter.mpr ⟨hju,ht⟩))
      apply le_trans _ hn
      exact mass_mono ha (fun i hi => mem_filter.mpr ⟨(mem_sdiff.mp hi).1,hmax i hi⟩)
    · rw [not_nonempty_iff_eq_empty.mp h]
      simpa [mass] using hA k
  refine ⟨hW, ?_⟩
  have heq : mass a (U \ W) + mass a W = mass a U := sum_sdiff hW
  exact heq.ge.trans (add_le_add hE le_rfl)

theorem separated {U : Jobs} {w a A : ℕ → ℝ} {q : ℕ} {S : ℕ → Jobs}
    (g : Good U w a A q ∅ S) {k i j : ℕ} (hk : k < q)
    (hi : i ∈ S k) (hj : j ∉ S k) : priority S q j < priority S q i := by
  have sub : seen S q j ⊆ seen S q i := by
    intro l hl
    obtain ⟨hlq,hjl⟩ := mem_filter.mp hl
    have hlk : l ≤ k := le_of_not_gt (fun h =>
      hj (g.nested k l h.le (mem_range.mp hlq) hjl))
    exact mem_filter.mpr ⟨hlq, g.nested l k hlk hk hi⟩
  have strict : seen S q j ⊂ seen S q i :=
    (ssubset_iff_of_subset sub).mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr hk,hi⟩,
      fun h => hj (mem_filter.mp h).2⟩
  exact Prod.Lex.lt_iff.mpr (.inl (card_lt_card strict))

theorem order_waits_less {U : Jobs} {w a A : ℕ → ℝ} {q : ℕ} {S : ℕ → Jobs}
    (ha : ∀ j, 0 ≤ a j) (g : Good U w a A q ∅ S) {k : ℕ} (hk : k < q) :
    waiting U a A (priority S q) k ⊆ S k := by
  intro j hj
  obtain ⟨_,hjw⟩ := mem_filter.mp hj
  by_contra h
  have hsub : (U.filter fun i => priority S q i ≤ priority S q j) ⊆ U \ S k := by
    intro i hi
    obtain ⟨hiU,hij⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨hiU,fun hmem => (not_lt_of_ge hij) (separated g hk hmem h)⟩
  have hval := g.valid k hk
  have heq : mass a (U \ S k) + mass a (S k) = mass a U := sum_sdiff hval.1
  have hbound : mass a (U \ S k) ≤ A k := by linarith only [heq,hval.2]
  exact (not_lt_of_ge ((mass_mono ha hsub).trans hbound)) hjw

theorem order_guarantee {L : Type} [LinearOrder L] {U : Jobs} {w a A : ℕ → ℝ}
    {q : ℕ} {S : ℕ → Jobs} (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j)
    (hA : ∀ k, 0 ≤ A k) (g : Good U w a A q ∅ S)
    (r : ℕ → L) (d : ℕ → ℝ) (hd : ∀ k < q, 0 ≤ d k) :
    objective U w a A q (priority S q) d ≤ 4 * objective U w a A q r d := by
  rw [cut_formula,cut_formula,mul_sum]
  apply sum_le_sum
  intro k hmem
  have hk := mem_range.mp hmem
  have hl := mass_mono hw (order_waits_less ha g hk)
  have hh := g.price k hk _ (waiting_covers U a A ha hA r k)
  rw [mul_left_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (hl.trans hh) (hd k hk)

theorem from_oracle {U : Jobs} {w a A : ℕ → ℝ} {q : ℕ} {C : ℕ → Jobs}
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j)
    (hA : Monotone A) (o : Oracle U w a A q C) :
    Good U w a A q ∅ (build w hw C q 1 ∅) := by
  apply build_good hw ha hA o q 1 ∅ (empty_subset _) le_rfl le_rfl
  intro k _
  simpa [mass] using mass_nn hw (C k)

end
end SAIL

#print axioms SAIL.distinct_order
#print axioms SAIL.cut_formula
#print axioms SAIL.waiting_covers
#print axioms SAIL.separated
#print axioms SAIL.order_waits_less
#print axioms SAIL.order_guarantee
#print axioms SAIL.from_oracle
