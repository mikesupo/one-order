import SAIL.History
import SAIL.CommonCost
import Mathlib.Data.Finset.Powerset
/- Exact finite existence, using all subsets. Complexity of the compressed
   algorithm is a separate argument in the companion note. -/
open Finset
namespace SAIL.J3
noncomputable section
variable {U P A Y S V : Jobs} {a w : ℕ → ℝ} {x y e : ℝ}

def Nested (L : Finset Jobs) := ∀ B ∈ L, ∀ D ∈ L, B ⊆ D ∨ D ⊆ B

def Ready (U : Jobs) (w a : ℕ → ℝ) (e x : ℝ) (P : Jobs) : Prop :=
  P ⊆ U ∧ ∃ L : Finset Jobs, Nested L ∧ (∀ B ∈ L, B ⊆ P) ∧
    ∀ E ⊆ U, mass w E ≤ x → ∃ B ∈ L, mass a E ≤ mass a B ∧ mass w B ≤ (4-e)*mass w E

theorem extend (old : Ready U w a e x P) (inc : P ⊆ V) (inside : V ⊆ U)
    (re : 0 ≤ 4-e) (price : mass w V ≤ (4-e)*x)
    (best : ∀ E ⊆ U, mass w E ≤ y → mass a E ≤ mass a V) :
    Ready U w a e y V := by
  obtain ⟨_,L,chain,sub,good⟩ := old
  refine ⟨inside,insert V L,?_,?_,?_⟩
  · intro B hb D hd
    rcases mem_insert.mp hb with rfl|h <;> rcases mem_insert.mp hd with rfl|g
    · exact .inl Subset.rfl
    · exact .inr ((sub _ g).trans inc)
    · exact .inl ((sub _ h).trans inc)
    · exact chain _ h _ g
  · intro B hb
    rcases mem_insert.mp hb with rfl|h
    · exact Subset.rfl
    · exact (sub _ h).trans inc
  · intro E hE h
    rcases le_total (mass w E) x with le | le
    · obtain ⟨B,hB,aa,ww⟩ := good E hE le
      exact ⟨B,mem_insert_of_mem hB,aa,ww⟩
    · exact ⟨V,mem_insert_self _ _,best E hE h,price.trans (mul_le_mul_of_nonneg_left le re)⟩

def Top (U : Jobs) (w a : ℕ → ℝ) (x : ℝ) (P : Jobs) :=
  P ⊆ U ∧ mass w P ≤ x ∧ ∀ E ⊆ U, mass w E ≤ x → mass a E ≤ mass a P

theorem top_exists (U : Jobs) (w a : ℕ → ℝ) (hx : 0 ≤ x) : ∃ P, Top U w a x P := by
  let F := U.powerset.filter fun E => mass w E ≤ x
  have ne : F.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simpa [mass]⟩⟩
  obtain ⟨P,hp,go⟩ := exists_max_image F (mass a) ne
  obtain ⟨pp,ww⟩ := mem_filter.mp hp
  exact ⟨P,mem_powerset.mp pp,ww,fun E sub le => go E (mem_filter.mpr ⟨mem_powerset.mpr sub,le⟩)⟩

def histories (U : Jobs) (w a : ℕ → ℝ) (e x : ℝ) : Finset Jobs := by
  classical
  exact U.powerset.filter (Ready U w a e x)

def H (U : Jobs) (w a : ℕ → ℝ) (e x : ℝ) : ℝ :=
  if ne : (histories U w a e x).Nonempty then
    mass w (Classical.choose (exists_min_image _ (mass w) ne))
  else 10*x

theorem lowerH (old : Ready U w a e x P) : H U w a e x ≤ mass w P := by
  classical
  have mem : P ∈ histories U w a e x := mem_filter.mpr ⟨mem_powerset.mpr old.1,old⟩
  have ne : (histories U w a e x).Nonempty := ⟨P,mem⟩
  rw [H,dif_pos ne]
  exact (Classical.choose_spec (exists_min_image _ (mass w) ne)).2 P mem

theorem attain (h : H U w a e x < 10*x) :
    ∃ P, Ready U w a e x P ∧ mass w P = H U w a e x := by
  classical
  unfold H at *
  split at h
  · rename_i ne
    have pick := Classical.choose_spec (exists_min_image _ (mass w) ne)
    rw [dif_pos ne]
    exact ⟨_,(mem_filter.mp pick.1).2,rfl⟩
  · exact (lt_irrefl _ h).elim

theorem finish (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    (re : 0 ≤ 4-e) (old : Ready U w a e x P) (top : Top U w a y Y)
    (lim : mass w P + mass w Y ≤ (4-e)*x) :
    Ready U w a e y (P ∪ Y) :=
  extend old subset_union_left (union_subset old.1 top.1) re ((mass_union hw _ _).trans lim)
    (fun E hE le => (top.2.2 E hE le).trans (mass_mono ha subset_union_right))

theorem escape_cost (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i)
    (re : 0 ≤ 4-e) {z b : ℝ} {C : Cuts w}
    (old : Ready U w a e z P) (ax : Top U w a x A) (ay : Top U w a y Y)
    (le : mass w P + b ≤ (4-e)*z) (bY : b ≤ y)
    (endcost : mass w P + y ≤ (4-e)*x) (esc : Escape w a C P A Y b) :
    H U w a e y ≤ mass w P + y := by
  have yt := ay.2.1
  have cov : Y ⊆ P ∪ (Y \ P) := by
    intro j hj
    by_cases h : j ∈ P
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hj,h⟩)
  have sub : P ∪ (Y \ P) ⊆ U := union_subset old.1 (sdiff_subset.trans ay.1)
  have done : ∀ V : Jobs, Ready U w a e y V → mass w V ≤ mass w P + y →
      H U w a e y ≤ mass w P + y := fun V ok cap => (lowerH ok).trans cap
  rcases esc with h|⟨R,hr,_,cheap,hit⟩|⟨j,hj,cheap,hit⟩
  · have v := (mass_union hw P (Y \ P)).trans (add_le_add (le_refl _) h)
    exact done _ (extend old subset_union_left sub re (v.trans le)
      (fun E hE he => (ay.2.2 E hE he).trans (mass_mono ha cov))) (by linarith)
  · have v := (mass_union hw P ((Y \ P) \ R)).trans (add_le_add (le_refl _) cheap)
    have inc : P ∪ ((Y \ P) \ R) ⊆ P ∪ (Y \ P) := union_subset subset_union_left (sdiff_subset.trans subset_union_right)
    have stage := extend old subset_union_left (inc.trans sub) re (v.trans le)
      (fun E hE he => (ax.2.2 E hE he).trans hit)
    have u := (mass_union hw P (Y \ P)).trans
      (add_le_add (le_refl _) ((mass_mono hw sdiff_subset).trans yt))
    exact done _ (extend stage inc sub re (u.trans endcost)
      (fun E hE he => (ay.2.2 E hE he).trans (mass_mono ha cov))) u
  · have inc : P ⊆ insert j (P ∪ A) := subset_union_left.trans (subset_insert _ _)
    have vu := insert_subset (ay.1 (sdiff_subset hj)) (union_subset old.1 ax.1)
    have extra := mass_union hw (P ∪ A) {j}
    rw [show (P ∪ A) ∪ {j} = insert j (P ∪ A) by ext i; simp [or_comm,or_assoc,or_left_comm]] at extra
    simp only [mass,sum_singleton] at extra
    have cap : mass w (insert j (P ∪ A)) ≤ mass w P + b := by
      have t := mass_union hw P A
      unfold mass at t cheap ⊢
      linarith
    exact done _ (extend old inc vu re (cap.trans le)
      (fun E hE he => (ay.2.2 E hE he).trans hit)) (by linarith)

theorem exact_routes (U : Jobs) (w a : ℕ → ℝ)
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j) (he : 0 < e) (hs : e ≤ 1) :
    Routes U w a (allCuts w) e (H U w a e) := by
  have re : 0 ≤ 4-e := by linarith
  constructor
  · intro x y hx xy cost
    obtain ⟨P,hp,eq⟩ := attain (show H U w a e x < 10*x by nlinarith)
    obtain ⟨Y,ty⟩ := top_exists U w a (hx.le.trans xy)
    exact (lowerH (finish hw ha re hp ty (by linarith [ty.2.1]))).trans
      ((mass_union hw _ _).trans (by linarith [ty.2.1]))
  · intro u z x y t hu uz zx xy cost slack
    obtain ⟨B,hb,eq⟩ := attain (show H U w a e u < 10*u by nlinarith)
    obtain ⟨Z,tz⟩ := top_exists U w a (hu.le.trans uz)
    obtain ⟨A,ta⟩ := top_exists U w a ((hu.le.trans uz).trans zx)
    obtain ⟨Y,ty⟩ := top_exists U w a (((hu.le.trans uz).trans zx).trans xy)
    have old := finish hw ha re hb tz (by linarith [tz.2.1])
    refine ⟨B ∪ Z,A,Y,ty.1,(mass_union hw _ _).trans (by linarith [tz.2.1]),
      ta.2.1,ty.2.1,ty.2.2 A ta.1 (ta.2.1.trans xy),?_,?_⟩
    · intro E sub cap
      have zc : mass w E ≤ z := by nlinarith [mass_nn hw E]
      exact (tz.2.2 E (sub.trans ty.1) zc).trans (mass_mono ha subset_union_right)
    · intro l c esc
      have tp : 0 ≤ t := by
        by_contra! lt
        nlinarith [mul_pos he (show 0 < x-8*t by linarith)]
      exact escape_cost hw ha re old ta ty l (by linarith) c esc

end
end SAIL.J3
#print axioms SAIL.J3.extend
#print axioms SAIL.J3.top_exists
#print axioms SAIL.J3.lowerH
#print axioms SAIL.J3.attain
#print axioms SAIL.J3.finish
#print axioms SAIL.J3.escape_cost
#print axioms SAIL.J3.exact_routes
