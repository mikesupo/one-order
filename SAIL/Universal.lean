import SAIL.AllTargets
import SAIL.FactorFour
import SAIL.Checks

/- S.A.I.L. / Michael S. Moniz
   One order, chosen before any delivery data. The comparison is pointwise
   at every supply level and hence holds for all nonnegative gap vectors. -/
open Finset
namespace SAIL
noncomputable section
variable {U : Jobs} {w a : ℕ → ℝ} {M : CoverFamily U w a} {P : ℕ → Jobs}

theorem increasing_separation (hm : Monotone P) {n i j l : ℕ}
    (hi : i ≤ n) (hj : j ∈ P i) (hl : l ∉ P i) :
    priority P (n+1) l < priority P (n+1) j := by
  have sub : seen P (n+1) l ⊆ seen P (n+1) j := by
    intro k hk
    obtain ⟨hk',hlk⟩ := mem_filter.mp hk
    by_cases le : i ≤ k
    · exact mem_filter.mpr ⟨hk',hm le hj⟩
    · exact (hl (hm (le_of_not_ge le) hlk)).elim
  have strict : seen P (n+1) l ⊂ seen P (n+1) j :=
    (ssubset_iff_of_subset sub).mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),hj⟩,
      fun h => hl (mem_filter.mp h).2⟩
  exact Prod.Lex.lt_iff.mpr (.inl (card_lt_card strict))

theorem trace_waits (h : follows M P) (ha : ∀ j, 0 ≤ a j)
    (A : ℕ → ℝ) (k i : ℕ) (hi : i ≤ U.card) (hc : mass a U ≤ A k + mass a (P i)) :
    waiting U a A (priority P (U.card+1)) k ⊆ P i := by
  intro j hj
  obtain ⟨_,hjw⟩ := mem_filter.mp hj
  by_contra hj'
  have hsub : (U.filter fun l => priority P (U.card+1) l ≤ priority P (U.card+1) j)
      ⊆ U \ P i := by
    intro l hl
    obtain ⟨hlu,hlj⟩ := mem_filter.mp hl
    exact mem_sdiff.mpr ⟨hlu,fun hh =>
      (not_lt_of_ge hlj) (increasing_separation (expansion_mono h) hi hh hj')⟩
  have heq : mass a (U \ P i) + mass a (P i) = mass a U :=
    sum_sdiff (expansion_inside h i)
  have hbound : mass a (U \ P i) ≤ A k := by linarith only [heq,hc]
  exact (not_lt_of_ge ((mass_mono ha hsub).trans hbound)) hjw

theorem trace_pointwise {L : Type} [LinearOrder L] (h : follows M P)
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j) (hn : 0 < U.card)
    (A : ℕ → ℝ) (hA : ∀ k, 0 ≤ A k) (k : ℕ) (r : ℕ → L) :
    2*scale U.card * mass w (waiting U a A (priority P (U.card+1)) k) ≤
    (8*scale U.card-1) * mass w (waiting U a A r k) := by
  have cv := waiting_covers U a A ha hA r k
  obtain ⟨i,hi,hc,hwgt⟩ := universal_cover h hw ha hn cv.1
  have hh := trace_waits h ha A k i hi (cv.2.trans (add_le_add le_rfl hc))
  exact (mul_le_mul_of_nonneg_left (mass_mono hw hh)
    (by unfold scale; positivity : 0 ≤ 2*scale U.card)).trans hwgt

theorem trace_cost {L : Type} [LinearOrder L] (h : follows M P)
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j) (hn : 0 < U.card)
    (A : ℕ → ℝ) (hA : ∀ k, 0 ≤ A k) (q : ℕ) (r : ℕ → L)
    (d : ℕ → ℝ) (hd : ∀ k < q, 0 ≤ d k) :
    2*scale U.card * objective U w a A q (priority P (U.card+1)) d ≤
    (8*scale U.card-1) * objective U w a A q r d := by
  rw [cut_formula,cut_formula,mul_sum,mul_sum]
  apply sum_le_sum
  intro k hk
  rw [mul_left_comm (2*scale U.card),mul_left_comm (8*scale U.card-1)]
  exact mul_le_mul_of_nonneg_left (trace_pointwise h hw ha hn A hA k r)
    (hd k (mem_range.mp hk))

def universalKey (U : Jobs) (w a : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) : ℕ → Rank :=
  priority (chain (roundedFamily U w a hw) hw) (U.card+1)

theorem jobs_only (U : Jobs) (w a : ℕ → ℝ) (hn : 0 < U.card)
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j) :
    let r := universalKey U w a hw
    Function.Injective r ∧
    ∀ (q : ℕ) (b : ℕ → ℝ), (∀ k, 0 ≤ b k) → mass a U ≤ stock b q →
      (∀ j ∈ U, need U a r j ≤ stock b q) ∧
      ∀ (d : ℕ → ℝ), (∀ k < q, 0 ≤ d k) → ∀ other : ℕ → ℕ,
        2*scale U.card * objective U w a (stock b) q r d ≤
        (8*scale U.card-1) * objective U w a (stock b) q other d := by
  exact ⟨distinct_order _ _,fun q b hb enough =>
    ⟨fun j _ => all_finished U a b q ha enough _ j,
     fun d hd other => trace_cost (chain_ok (roundedFamily U w a hw) hw) hw ha hn
       (stock b) (stock_nn hb) q other d hd⟩⟩

theorem jobs_only_width (U : Jobs) (H : ℝ) (w a : ℕ → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hH : 0 ≤ H) (js : List ℕ)
    (sub : js.toFinset ⊆ allowed U w H) :
    (table (units U (8*scale U.card) H w) a js).card ≤
      1 + 8 * U.card^2 * (U.card+1)^2 := by
  have h := table_width U (8*U.card*(U.card+1)) H w a hw hH js sub
  have eq : 8*scale U.card = ((8*U.card*(U.card+1) : ℕ) : ℝ) := by
    unfold scale; push_cast; ring
  rw [eq]
  exact h.trans_eq (by ring)

end
end SAIL

#print axioms SAIL.increasing_separation
#print axioms SAIL.trace_waits
#print axioms SAIL.trace_pointwise
#print axioms SAIL.trace_cost
#print axioms SAIL.jobs_only
#print axioms SAIL.jobs_only_width
