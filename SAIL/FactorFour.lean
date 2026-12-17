import SAIL.Rounding

/- S.A.I.L. | Michael S. Moniz
   The key depends only on jobs, q and the cumulative amounts A.
   Competitor ranks and the time increments enter only afterwards.
   The mathematical algorithm uses real-valued comparisons and arbitrary
   choices for tied optima. Complexity for rational data is in the paper. -/
open Finset
namespace SAIL
noncomputable section

def orderKey (U : Jobs) (w a A : ℕ → ℝ) (q : ℕ) (hw : ∀ j, 0 ≤ w j) : ℕ → Rank :=
  priority (build w hw (cheapest U w a A (4*scale q)) q 1 ∅) q

theorem orderKey_injective (U : Jobs) (w a A : ℕ → ℝ) (q : ℕ) (hw : ∀ j, 0 ≤ w j) :
    Function.Injective (orderKey U w a A q hw) := distinct_order _ _

theorem factor_four {L : Type} [LinearOrder L] (U : Jobs) (w a A : ℕ → ℝ) (q : ℕ)
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j)
    (hn : ∀ k, 0 ≤ A k) (hm : Monotone A)
    (r : ℕ → L) (d : ℕ → ℝ) (hd : ∀ k < q, 0 ≤ d k) :
    objective U w a A q (orderKey U w a A q hw) d ≤ 4 * objective U w a A q r d :=
  order_guarantee hw ha hn (from_oracle hw ha hm (oracle_correct hw hn)) r d hd

-- Input b k is delivery number k+1. All supplies can be nonnegative.
def stock (b : ℕ → ℝ) (k : ℕ) : ℝ := ∑ i ∈ range k, b i

theorem stock_nn {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) (k : ℕ) : 0 ≤ stock b k :=
  sum_nonneg fun i _ => hb i

theorem stock_mono {b : ℕ → ℝ} (hb : ∀ i, 0 ≤ b i) : Monotone (stock b) :=
  fun _ _ h => sum_le_sum_of_subset_of_nonneg (range_mono h) (fun i _ _ => hb i)

-- Validity at the terminal cut, for every order.
theorem all_finished {L : Type} [LinearOrder L] (U : Jobs) (a b : ℕ → ℝ) (q : ℕ)
    (ha : ∀ j, 0 ≤ a j) (enough : mass a U ≤ stock b q) (r : ℕ → L) (j : ℕ) :
    need U a r j ≤ stock b q :=
  (mass_mono ha (filter_subset _ _)).trans enough

-- The order exists before the dates and comparison order are selected.
theorem unknown_delivery_times (U : Jobs) (w a b : ℕ → ℝ) (q : ℕ)
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j) (hb : ∀ k, 0 ≤ b k)
    (enough : mass a U ≤ stock b q) :
    ∃ r : ℕ → Rank, Function.Injective r ∧
      (∀ j ∈ U, need U a r j ≤ stock b q) ∧
      ∀ (d : ℕ → ℝ), (∀ k < q, 0 ≤ d k) →
      ∀ other : ℕ → ℕ, objective U w a (stock b) q r d ≤
        4 * objective U w a (stock b) q other d :=
  ⟨orderKey U w a (stock b) q hw,orderKey_injective _ _ _ _ _ hw,
   fun j _ => all_finished U a b q ha enough _ j,
   fun d hd r => factor_four U w a (stock b) q hw ha (stock_nn hb) (stock_mono hb) r d hd⟩

end
end SAIL

#print axioms SAIL.orderKey_injective
#print axioms SAIL.factor_four
#print axioms SAIL.stock_nn
#print axioms SAIL.stock_mono
#print axioms SAIL.all_finished
#print axioms SAIL.unknown_delivery_times
