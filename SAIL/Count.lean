import SAIL.Grid
/- Every first failure is assigned a job, side, and residue modulo 16.
   At a fixed job and side the grid spacing identifies the price index,
   then the history band identifies the stride. -/
open Finset
namespace SAIL.J3
noncomputable section

def Tagged (e : ℝ) (w X h : ℕ → ℝ) (b : ℕ) (p : ℕ × ℕ) (c : ℕ × ℕ × ℕ) : Prop :=
  ∃ i : ℕ, i % (b+p.1) = p.2 ∧ i % 16 = c.2.2 ∧
    (1-28*e)*X i ≤ w c.1 ∧ w c.1 ≤ X i ∧
    let v := if c.2.1 = 0 then h i + 3*e else h i
    4-e-stride e (b+p.1) < v ∧ v ≤ 4-e-stride e (b+p.1) + 3*e

theorem separated {e : ℝ} (he : 0 < e) (small : 900*e ≤ 1)
    {X : ℕ → ℝ} (xp : ∀ i, 0 < X i)
    (geo : ∀ i d, X (i+d) = stride e d * X i)
    {i j : ℕ} (le : i+16 ≤ j) : X i < (1-28*e)*X j := by
  have hg : 1+32*e ≤ stride e (j-i) := by
    have h : (16:ℝ) ≤ ↑(j-i) := by exact_mod_cast (show 16 ≤ j-i by omega)
    nlinarith [stride_lo he (j-i)]
  have bound : 1 < (1-28*e)*stride e (j-i) := by
    have h1 := mul_le_mul_of_nonneg_left hg (show 0 ≤ 1-28*e by linarith)
    nlinarith [mul_le_mul_of_nonneg_right small he.le]
  have eq := geo i (j-i)
  rw [Nat.add_sub_of_le (by omega : i ≤ j)] at eq
  rw [eq,← mul_assoc]
  simpa using mul_lt_mul_of_pos_right bound (xp i)

theorem tag_unique {e : ℝ} (he : 0 < e) (small : 900*e ≤ 1)
    {w X h : ℕ → ℝ} (xp : ∀ i, 0 < X i)
    (geo : ∀ i d, X (i+d) = stride e d * X i)
    {b : ℕ} {p p' : ℕ × ℕ} {c : ℕ × ℕ × ℕ}
    (l : 2 ≤ stride e (b+p.1)) (l' : 2 ≤ stride e (b+p'.1))
    (one : Tagged e w X h b p c) (two : Tagged e w X h b p' c) : p = p' := by
  obtain ⟨i,hi,ri,wi,vi,si⟩ := one
  obtain ⟨j,hj,rj,wj,vj,sj⟩ := two
  have ij : i = j := by
    have a : ¬ i+16 ≤ j := fun le => not_lt_of_ge (wj.trans vi) (separated he small xp geo le)
    have z : ¬ j+16 ≤ i := fun le => not_lt_of_ge (wi.trans vj) (separated he small xp geo le)
    omega
  subst j
  dsimp only at si sj
  have first : p.1 = p'.1 := by
    rcases lt_trichotomy p.1 p'.1 with lt | eq | gt
    · linarith [stride_gap he (Nat.add_lt_add_left lt b) l]
    · exact eq
    · linarith [stride_gap he (Nat.add_lt_add_left gt b) l']
  rw [first] at hi
  exact Prod.ext first (hi.symm.trans hj)

theorem count_tags (U : SetJ) (k b : ℕ) (hk : 8 ≤ k) (hn : U.card ≤ k^3)
    {e : ℝ} (he : 0 < e) (small : 900*e ≤ 1)
    {w X h : ℕ → ℝ} (xp : ∀ i, 0 < X i)
    (geo : ∀ i d, X (i+d) = stride e d * X i)
    (window : ∀ l < k, 2 ≤ stride e (b+l))
    (tags : ∀ p ∈ range k ×ˢ range (36*k^2),
      ∃ c ∈ U ×ˢ (range 2 ×ˢ range 16), Tagged e w X h b p c) : False := by
  classical
  let src := range k ×ˢ range (36*k^2)
  let tgt := U ×ˢ (range 2 ×ˢ range 16)
  let f := fun p => if hp : p ∈ src then Classical.choose (tags p hp) else (0,0,0)
  have spec : ∀ p ∈ src, f p ∈ tgt ∧ Tagged e w X h b p (f p) := by
    intro p hp
    simp only [f,dif_pos hp]
    exact Classical.choose_spec (tags p hp)
  have inj : Set.InjOn f ↑src := by
    intro p hp z hz eq
    have a := (spec p hp).2
    rw [eq] at a
    exact tag_unique he small xp geo
      (window _ (mem_range.mp (mem_product.mp hp).1))
      (window _ (mem_range.mp (mem_product.mp hz).1)) a (spec z hz).2
  have cap := card_le_card_of_injOn f (fun p hp => (spec p hp).1) inj
  simp only [src,tgt,card_product,card_range] at cap
  have pos : 0 < k := by omega
  nlinarith [show 0 < k^3 by positivity]

end
end SAIL.J3
#print axioms SAIL.J3.separated
#print axioms SAIL.J3.tag_unique
#print axioms SAIL.J3.count_tags
