import SAIL.Table
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean

/- S.A.I.L. | Michael S. Moniz
   Every guessed largest weight H produces a table. The union approximates
   every target simultaneously. Use N = |U| + 1 so even U = ∅ is covered. -/
open Finset
namespace SAIL
noncomputable section

def bucketCount (U : Jobs) : ℝ := (U.card:ℝ) + 1

def units (U : Jobs) (D H : ℝ) (w : ℕ → ℝ) (j : ℕ) : ℝ :=
  (⌈bucketCount U * D * w j / H⌉ : ℤ)

def allowed (U : Jobs) (w : ℕ → ℝ) (H : ℝ) : Jobs := U.filter fun j => w j ≤ H

def rows (U : Jobs) (w a : ℕ → ℝ) (D H : ℝ) :=
  table (units U D H w) a (allowed U w H).toList

def menu (U : Jobs) (w a : ℕ → ℝ) (D : ℝ) :=
  (insert (0:ℝ) (U.image w)).biUnion (rows U w a D)

theorem row_spec (U : Jobs) (w a : ℕ → ℝ) (D H : ℝ) :
    Represents (rows U w a D H) (units U D H w) a (allowed U w H) := by
  simpa only [toList_toFinset] using
    table_correct (units U D H w) a _ (nodup_toList (allowed U w H))

theorem unit_bounds (U : Jobs) (w : ℕ → ℝ) (D H : ℝ) (hH : 0 ≤ H)
    (hw : ∀ j, 0 ≤ w j) {j : ℕ} (hj : j ∈ allowed U w H) :
    bucketCount U * D * w j ≤ units U D H w j * H ∧
    units U D H w j * H ≤ bucketCount U * D * w j + H := by
  rcases hH.eq_or_lt with hz | hp
  · have h0 := le_antisymm ((mem_filter.mp hj).2.trans hz.ge) (hw j)
    rw [← hz, h0]
    simp
  · unfold units
    constructor
    · exact (div_le_iff₀ hp).mp (Int.le_ceil _)
    · have h := mul_le_mul_of_nonneg_right
        (Int.ceil_lt_add_one (bucketCount U * D * w j / H)).le hp.le
      rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at h
      exact h

theorem rounded_price (U : Jobs) (w : ℕ → ℝ) (D H : ℝ) (hH : 0 ≤ H)
    (hw : ∀ j, 0 ≤ w j) {S E : Jobs} (hs : S ⊆ allowed U w H) (he : E ⊆ allowed U w H)
    (hmax : H ≤ mass w E) (eq : mass (units U D H w) S = mass (units U D H w) E) :
    D * mass w S ≤ (D+1) * mass w E := by
  have low : bucketCount U * D * mass w S ≤ mass (units U D H w) S * H := by
    unfold mass
    rw [mul_sum,sum_mul]
    exact sum_le_sum fun j hj => (unit_bounds U w D H hH hw (hs hj)).1
  have high : mass (units U D H w) E * H ≤ bucketCount U * D * mass w E + (E.card:ℝ)*H := by
    unfold mass
    rw [sum_mul,mul_sum,← nsmul_eq_mul,← sum_const,← sum_add_distrib]
    exact sum_le_sum fun j hj => (unit_bounds U w D H hH hw (he hj)).2
  have ec : E.card ≤ U.card := card_le_card (he.trans (filter_subset _ _))
  have ec' : (E.card:ℝ) ≤ (U.card:ℝ) := by exact_mod_cast ec
  have cn : (E.card:ℝ) ≤ bucketCount U := ec'.trans (le_add_of_nonneg_right zero_le_one)
  have pos : 0 < bucketCount U := by unfold bucketCount; positivity
  have extra := mul_le_mul cn hmax hH pos.le
  rw [eq] at low
  apply le_of_mul_le_mul_left _ pos
  linarith only [low,high,extra]

theorem dominates (U : Jobs) (w a : ℕ → ℝ) (D : ℝ)
    (hw : ∀ j, 0 ≤ w j) {E : Jobs} (he : E ⊆ U) :
    ∃ S ∈ menu U w a D, S ⊆ U ∧ mass a E ≤ mass a S ∧ D * mass w S ≤ (D+1) * mass w E := by
  have guess : ∃ H ∈ insert (0:ℝ) (U.image w), 0 ≤ H ∧ H ≤ mass w E ∧ E ⊆ allowed U w H := by
    by_cases h : E.Nonempty
    · obtain ⟨j,hj,hmax⟩ := exists_max_image _ w h
      exact ⟨w j, mem_insert_of_mem (mem_image_of_mem w (he hj)), hw j,
        single_le_sum (fun i _ => hw i) hj, fun i hi => mem_filter.mpr ⟨he hi,hmax i hi⟩⟩
    · rw [not_nonempty_iff_eq_empty.mp h]
      exact ⟨0,mem_insert_self _ _,le_rfl,mass_nn hw ∅,empty_subset _⟩
  obtain ⟨H,hmem,hH,hmax,he'⟩ := guess
  have spec := row_spec U w a D H
  obtain ⟨S,hs,eq,le⟩ := spec.best E he'
  have hs' := spec.sub S hs
  exact ⟨S,mem_biUnion.mpr ⟨H,hmem,hs⟩,hs'.trans (filter_subset _ _),le,
    rounded_price U w D H hH hw hs' he' hmax eq⟩

def options (U : Jobs) (w a A : ℕ → ℝ) (D : ℝ) (k : ℕ) : Finset Jobs := by
  classical
  exact (menu U w a D).filter (covers U a A k)

def cheapest (U : Jobs) (w a A : ℕ → ℝ) (D : ℝ) (k : ℕ) : Jobs :=
  if h : (options U w a A D k).Nonempty then Classical.choose (exists_min_image _ (mass w) h)
  else ∅

theorem oracle_correct {U : Jobs} {w a A : ℕ → ℝ} {q : ℕ}
    (hw : ∀ j, 0 ≤ w j) (hA : ∀ k, 0 ≤ A k) :
    Oracle U w a A q (cheapest U w a A (4 * scale q)) := by
  classical
  let D := 4 * scale q
  have ok (k : ℕ) (E : Jobs) (he : covers U a A k E) :
      ∃ S ∈ options U w a A D k, D * mass w S ≤ (D+1) * mass w E := by
    obtain ⟨S,hs,hsub,le,hp⟩ := dominates U w a D hw he.1
    have cv : covers U a A k S := ⟨hsub,he.2.trans (add_le_add le_rfl le)⟩
    exact ⟨S,mem_filter.mpr ⟨hs,cv⟩,hp⟩
  have ne (k : ℕ) : (options U w a A D k).Nonempty := by
    obtain ⟨S,hs,_⟩ := ok k U ⟨Subset.rfl,le_add_of_nonneg_left (hA k)⟩
    exact ⟨S,hs⟩
  constructor
  · intro k _
    unfold cheapest
    rw [dif_pos (ne k)]
    exact (mem_filter.mp (Classical.choose_spec (exists_min_image _ (mass w) (ne k))).1).2
  · intro k _ E he
    obtain ⟨S,hs,hp⟩ := ok k E he
    unfold cheapest
    rw [dif_pos (ne k)]
    have le := (Classical.choose_spec (exists_min_image _ (mass w) (ne k))).2 S hs
    exact (mul_le_mul_of_nonneg_left le (by unfold scale; positivity : 0 ≤ 4 * scale q)).trans hp

end
end SAIL

#print axioms SAIL.row_spec
#print axioms SAIL.unit_bounds
#print axioms SAIL.rounded_price
#print axioms SAIL.dominates
#print axioms SAIL.oracle_correct
