import SAIL.Count
/- Reachability interface and the finite obstruction bound. -/
open Finset
namespace SAIL.J3
noncomputable section

-- H is an absolute cost. X i is a price, h i is H(X i)/X i.
-- The second clause allows an extension via z before trying to reach y.
structure Routes (U : SetJ) (w a : ℕ → ℝ) (C : Cuts w) (e : ℝ) (H : ℝ → ℝ) : Prop where
  direct : ∀ x y : ℝ, 0 < x → x ≤ y → H x + y ≤ (4-e)*x → H y ≤ H x + y
  via : ∀ u z x y t : ℝ, 0 < u → u ≤ z → z ≤ x → x ≤ y →
    H u + z ≤ (4-e)*u → (1+e/8)*(x-8*t) ≤ z →
    ∃ P A Y : SetJ, Y ⊆ U ∧ mass w P ≤ H u + z ∧ mass w A ≤ x ∧
      mass w Y ≤ y ∧ mass a A ≤ mass a Y ∧
      (∀ E ⊆ Y, mass w E ≤ x-8*t → mass a E ≤ mass a P) ∧
      (mass w P + (y-20*t) ≤ (4-e)*z → mass w P + y ≤ (4-e)*x →
        Escape w a C P A Y (y-20*t) → H y ≤ mass w P + y)

variable {U : SetJ} {w a : ℕ → ℝ} {C : Cuts w} {H : ℝ → ℝ} {e : ℝ}

theorem nearby (routes : Routes U w a C e H)
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j)
    (he : 0 < e) (hs : 900*e ≤ 1) {q u x y r : ℝ}
    (qlo : 2+48*e ≤ q) (err : 4-e ≤ r*q+3*e) (req : r+q = 4-e)
    (hu : 0 < u) (xx : x = q*u) (yy : y = q*x)
    (early : H u ≤ r*u) (late : r*y < H y) :
    ∃ j ∈ U, Near x y (e*x) (w j) := by
  have xp : 0 < x := by rw [xx]; exact mul_pos (by linarith) hu
  have tp := mul_pos he xp
  have small := mul_le_mul_of_nonneg_right hs xp.le
  have hy : 2*x+48*(e*x) ≤ y := by nlinarith [mul_le_mul_of_nonneg_right qlo xp.le]
  have quo : 2*u ≤ x := by nlinarith
  let z := x-6*(e*x)
  have uz : u ≤ z := by unfold z; linarith
  have budget : H u + z ≤ (4-e)*u := by
    unfold z
    nlinarith only [early,xx,tp,congrArg (fun a : ℝ => a*u) req]
  have rep : (1+e/8)*(x-8*(e*x)) ≤ z := by
    unfold z
    nlinarith only [tp,mul_pos he tp]
  obtain ⟨P,A,Y,sub,hp,pa,py,ay,cv,route⟩ :=
    routes.via u z x y (e*x) hu uz (by unfold z; linarith) (by linarith) budget rep
  have bound : mass w P ≤ r*x-4*(e*x) := by
    have aux : (4-e)*u ≤ r*x+3*e*u := by
      rw [xx]; nlinarith only [mul_le_mul_of_nonneg_right err hu.le]
    unfold z at hp
    nlinarith only [hp,aux,early,xx,congrArg (fun a : ℝ => a*u) req,
      mul_le_mul_of_nonneg_left quo he.le,tp]
  by_contra no
  have far : ∀ j ∈ Y \ P, ¬Near x y (e*x) (w j) :=
    fun j hj h => no ⟨j,sub (sdiff_subset hj),h⟩
  have esc := split_escape C hw ha tp (by linarith) hy pa py ay cv far
  have total : mass w P + y ≤ (4-e)*x-4*(e*x) := by
    nlinarith only [bound,yy,congrArg (fun a : ℝ => a*x) req]
  have p1 : mass w P + (y-20*(e*x)) ≤ (4-e)*z := by
    unfold z
    nlinarith only [total,mul_pos he tp]
  have up := route p1 (by linarith) esc
  have aux : (4-e)*x ≤ r*y+3*(e*x) := by
    rw [yy]; nlinarith only [mul_le_mul_of_nonneg_right err xp.le]
  linarith

set_option maxHeartbeats 650000 in
theorem failure_impossible (routes : Routes U w a C e H)
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j)
    (k : ℕ) (hk : 8 ≤ k) (hn : U.card ≤ k^3) (he : 0 < e)
    (es : 144*(k:ℝ)^2*e = 1) (X h : ℕ → ℝ)
    (xp : ∀ i, 0 < X i) (geo : ∀ i d, X (i+d) = stride e d * X i)
    (norm : ∀ i, H (X i) = h i * X i)
    (init : ∀ d, stride e d ≤ 3 → ∀ i < 2*d, h i = 0)
    (stop : ∃ N, ∀ i ≥ N, 4 ≤ h i) : False := by
  have kr : 8 ≤ (k:ℝ) := by exact_mod_cast hk
  have hs : 900*e ≤ 1 := by
    have k2 : (64:ℝ) ≤ (k:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right k2 he.le]
  have v : (12*(k:ℝ)*e)^2 = e := by nlinarith only [congrArg (fun a : ℝ => a*e) es]
  have kp : 0 < (k:ℝ) := by linarith
  have small : 12*(k:ℝ)*e ≤ 1 := by nlinarith
  obtain ⟨b,bl,window⟩ := stride_window k hk he es
  apply count_tags U k b hk hn he hs (w := w) (h := h) xp geo
    (fun l hl => by linarith [(window l hl).1])
  intro p hp
  obtain ⟨hl,hj⟩ := mem_product.mp hp
  let d := b+p.1
  let q := stride e d
  let r := 4-e-q
  have lo : 2+48*e ≤ q := (window p.1 (mem_range.mp hl)).1
  have hi : q ≤ 2+12*k*e := (window p.1 (mem_range.mp hl)).2
  have q3 : q ≤ 3 := by linarith
  have eq : r+q = 4-e := by unfold r; ring
  have err : 4-e ≤ r*q+3*e := by
    have qs : (q-2)^2 ≤ e := by
      rw [← v] -- only change right hand side
      nlinarith [show 0 < 12*(k:ℝ)*e by positivity]
    unfold r
    nlinarith [mul_le_mul_of_nonneg_left q3 he.le]
  have jlt : p.2 < d := (mem_range.mp hj).trans_le (bl.trans (Nat.le_add_right b p.1))
  obtain ⟨N,last⟩ := stop
  obtain ⟨i,di,modi,pr,good,bad⟩ := first_bad h r d p.2 jlt
    (fun j hj => by rw [init d q3 j hj]; linarith) ⟨N,fun j hj => by linarith [last j hj]⟩
  have xx : X i = q*X (i-d) := by
    have g := geo (i-d) d
    rw [Nat.sub_add_cancel di] at g
    exact g
  have yy : X (i+d) = q*X i := geo i d
  have up : H (X i)+X (i+d) ≤ (4-e)*X i := by
    rw [norm i,yy]
    nlinarith only [mul_le_mul_of_nonneg_right good (xp i).le,congrArg (fun a : ℝ => a*X i) eq]
  have dir := routes.direct _ _ (xp i) (by rw [yy]; nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ q by linarith) (xp i).le, xp i]) up
  have du : h (i+d)*q ≤ h i+q := by
    apply le_of_mul_le_mul_right _ (xp i)
    rw [norm,norm,yy] at dir
    nlinarith only [dir]
  have eb : H (X (i-d)) ≤ r*X (i-d) := by
    rw [norm]; exact mul_le_mul_of_nonneg_right pr (xp _).le
  have lb : r*X (i+d) < H (X (i+d)) := by
    rw [norm]; exact mul_lt_mul_of_pos_right bad (xp _)
  obtain ⟨j,hj',near⟩ := nearby routes hw ha he hs lo err eq (xp _) xx yy eb lb
  rcases near with left | right
  · refine ⟨(j,0,i%16),mem_product.mpr ⟨hj',mem_product.mpr
      ⟨mem_range.mpr (by dsimp; decide),mem_range.mpr (Nat.mod_lt _ (by decide))⟩⟩,i,modi,rfl,
      ?_,left.2,?_⟩
    · linarith [left.1]
    · change r < h i+3*e ∧ h i+3*e ≤ r+3*e
      constructor <;> linarith only [mul_lt_mul_of_pos_right bad (show 0 < q by linarith),err,du,eq,good]
  · refine ⟨(j,1,(i+d)%16),mem_product.mpr ⟨hj',mem_product.mpr
      ⟨mem_range.mpr (by dsimp; decide),mem_range.mpr (Nat.mod_lt _ (by decide))⟩⟩,i+d,
      ?_,rfl,?_,right.2,?_⟩
    · exact (Nat.add_mod_right i d).trans modi
    · have h2 : 2*X i ≤ X (i+d) := by rw [yy]; nlinarith only [mul_le_mul_of_nonneg_right (show 2 ≤ q by linarith) (xp i).le, xp i]
      linarith only [mul_le_mul_of_nonneg_left h2 he.le,right.1,mul_pos he (xp i)]
    · change r < h (i+d) ∧ h (i+d) ≤ r+3*e
      refine ⟨bad,?_⟩
      apply le_of_mul_le_mul_right _ (show 0 < q by linarith)
      linarith only [good,err,du,eq,mul_le_mul_of_nonneg_left (show 1 ≤ q by linarith) he.le]

theorem round_margin (e : ℝ) : (4-e)*(1+e/8) ≤ 4-e/2 := by nlinarith [sq_nonneg e]

end
end SAIL.J3
#print axioms SAIL.J3.nearby
#print axioms SAIL.J3.failure_impossible
#print axioms SAIL.J3.round_margin
