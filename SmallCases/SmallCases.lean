/-
Michael S. Moniz | S.A.I.L. | One Order | Small-instance supplement
Reverse-prefix formulation. A job is a pair (work, weight).
For positive residual r the payment is the weight of the first reverse
prefix reaching r. Every nonempty comparison subset is listed explicitly.
Zero residual has payment zero on both sides. Orders are chosen before r.
-/
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OneOrder.Small
noncomputable section

abbrev Job := ℝ × ℝ

def Valid (X : Job) := 0 ≤ X.1 ∧ 0 ≤ X.2

def phi : ℝ := (1 + Real.sqrt 5) / 2

theorem phi_facts : 1 ≤ phi ∧ phi * phi = phi + 1 := by
  have q := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have h := Real.sqrt_nonneg 5
  unfold phi
  constructor <;> nlinarith

def bill2 (X Y : Job) (r : ℝ) : ℝ :=
  if r ≤ X.1 then X.2 else X.2 + Y.2

def good2 (c : ℝ) (X Y : Job) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ X.1 + Y.1 →
    (r ≤ X.1 → bill2 X Y r ≤ c * X.2) ∧
    (r ≤ Y.1 → bill2 X Y r ≤ c * Y.2) ∧
    bill2 X Y r ≤ c * (X.2 + Y.2)

def has2 (c : ℝ) (X Y : Job) := good2 c X Y ∨ good2 c Y X

theorem two_sorted (X Y : Job) (hx : Valid X) (hy : Valid Y) (xy : X.2 ≤ Y.2) :
    has2 phi X Y := by
  obtain ⟨p,q⟩ := phi_facts
  have px := mul_le_mul_of_nonneg_right p hx.2
  have py := mul_le_mul_of_nonneg_right p hy.2
  have wx := hx.2
  have wy := hy.2
  by_cases low : Y.1 ≤ X.1
  · left
    intro r _ _
    unfold bill2
    split <;> refine ⟨?_,?_,?_⟩ <;> intros <;> linarith
  by_cases small : Y.2 ≤ phi * X.2
  · right
    intro r _ _
    unfold bill2
    split <;> refine ⟨?_,?_,?_⟩ <;> intros <;> linarith
  · have aux := mul_le_mul_of_nonneg_left (le_of_not_ge small) (sub_nonneg.mpr p)
    have eq : (phi - 1) * (phi * X.2) = X.2 := by
      rw [← mul_assoc, sub_mul, one_mul, q]
      ring
    rw [eq] at aux
    left
    intro r _ _
    unfold bill2
    split <;> refine ⟨?_,?_,?_⟩ <;> intros <;> linarith

theorem two_upper (X Y : Job) (hx : Valid X) (hy : Valid Y) : has2 phi X Y := by
  rcases le_total X.2 Y.2 with h|h
  · exact two_sorted X Y hx hy h
  · exact Or.symm (two_sorted Y X hy hx h)

theorem two_lower {c : ℝ} (h : has2 c (1,1) (2,phi)) : phi ≤ c := by
  obtain ⟨p,q⟩ := phi_facts
  rcases h with h|h
  · have t := (h 2 (by norm_num) (by norm_num)).2.1 (by norm_num)
    norm_num [bill2] at t
    by_contra! bad
    have := mul_lt_mul_of_pos_right bad (show 0 < phi by linarith)
    linarith
  · have t := (h 1 (by norm_num) (by norm_num)).2.1 (by norm_num)
    norm_num [bill2] at t
    exact t

def bill3 (X Y Z : Job) (r : ℝ) : ℝ :=
  if r ≤ X.1 then X.2 else
  if r ≤ X.1 + Y.1 then X.2 + Y.2 else X.2 + Y.2 + Z.2

def good3 (c : ℝ) (X Y Z : Job) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ X.1 + Y.1 + Z.1 →
    (r ≤ X.1 → bill3 X Y Z r ≤ c * X.2) ∧
    (r ≤ Y.1 → bill3 X Y Z r ≤ c * Y.2) ∧
    (r ≤ Z.1 → bill3 X Y Z r ≤ c * Z.2) ∧
    (r ≤ X.1 + Y.1 → bill3 X Y Z r ≤ c * (X.2 + Y.2)) ∧
    (r ≤ X.1 + Z.1 → bill3 X Y Z r ≤ c * (X.2 + Z.2)) ∧
    (r ≤ Y.1 + Z.1 → bill3 X Y Z r ≤ c * (Y.2 + Z.2)) ∧
    bill3 X Y Z r ≤ c * (X.2 + Y.2 + Z.2)

def has3 (c : ℝ) (X Y Z : Job) :=
  good3 c X Y Z ∨ good3 c X Z Y ∨ good3 c Y X Z ∨
  good3 c Y Z X ∨ good3 c Z X Y ∨ good3 c Z Y X

set_option maxHeartbeats 1800000 in
theorem three_sorted (X Y Z : Job) (hx : Valid X) (hy : Valid Y) (hz : Valid Z)
    (xy : X.2 ≤ Y.2) (yz : Y.2 ≤ Z.2) : has3 2 X Y Z := by
  obtain ⟨ax,wx⟩ := hx
  obtain ⟨ay,wy⟩ := hy
  obtain ⟨az,wz⟩ := hz
  by_cases big : X.2 + Y.2 ≤ Z.2
  · left
    intro r _ _
    unfold bill3
    split_ifs <;> refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> linarith
  by_cases mid : Y.2 ≤ 2*X.2
  · rcases le_total Y.1 X.1 with h|h
    · right; left
      intro r _ _
      unfold bill3
      split_ifs <;> refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> linarith
    · right; right; right; left
      intro r _ _
      unfold bill3
      split_ifs <;> refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> linarith
  · rcases le_total Z.1 Y.1 with h|h
    · left
      intro r _ _
      unfold bill3
      split_ifs <;> refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> linarith
    · right; left
      intro r _ _
      unfold bill3
      split_ifs <;> refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> linarith

theorem has3_swap12 {X Y Z : Job} {c : ℝ} (h : has3 c Y X Z) : has3 c X Y Z := by
  unfold has3 at *
  tauto

theorem has3_swap23 {X Y Z : Job} {c : ℝ} (h : has3 c X Z Y) : has3 c X Y Z := by
  unfold has3 at *
  tauto

theorem three_upper (X Y Z : Job) (hx : Valid X) (hy : Valid Y) (hz : Valid Z) :
    has3 2 X Y Z := by
  rcases le_total X.2 Y.2 with xy|yx
  · rcases le_total Y.2 Z.2 with yz|zy
    · exact three_sorted X Y Z hx hy hz xy yz
    rcases le_total X.2 Z.2 with xz|zx
    · exact has3_swap23 (three_sorted X Z Y hx hz hy xz zy)
    · exact has3_swap23 (has3_swap12 (three_sorted Z X Y hz hx hy zx xy))
  · rcases le_total X.2 Z.2 with xz|zx
    · exact has3_swap12 (three_sorted Y X Z hy hx hz yx xz)
    rcases le_total Y.2 Z.2 with yz|zy
    · exact has3_swap12 (has3_swap23 (three_sorted Y Z X hy hz hx yz zx))
    · exact has3_swap12 (has3_swap23 (has3_swap12 (three_sorted Z Y X hz hy hx zy yx)))

theorem three_lower {c : ℝ} (h : has3 c (1,1) (2,2) (4,3)) : 2 ≤ c := by
  rcases h with h|h|h|h|h|h
  · have t := (h 4 (by norm_num) (by norm_num)).2.2.1 (by norm_num)
    norm_num [bill3] at t
    linarith
  · have t := (h 2 (by norm_num) (by norm_num)).2.2.1 (by norm_num)
    norm_num [bill3] at t
    linarith
  · have t := (h 1 (by norm_num) (by norm_num)).2.1 (by norm_num)
    norm_num [bill3] at t
    linarith
  · have t := (h 1 (by norm_num) (by norm_num)).2.2.1 (by norm_num)
    norm_num [bill3] at t
    linarith
  · have t := (h 1 (by norm_num) (by norm_num)).2.1 (by norm_num)
    norm_num [bill3] at t
    linarith
  · have t := (h 1 (by norm_num) (by norm_num)).2.2.1 (by norm_num)
    norm_num [bill3] at t
    linarith

/-- Least uniform bound for all two-job lists. -/
theorem two_sharp : IsLeast {c : ℝ | ∀ X Y, Valid X → Valid Y → has2 c X Y} phi := by
  refine ⟨two_upper, ?_⟩
  intro c hc
  apply two_lower
  apply hc (1,1) (2,phi)
  · norm_num [Valid]
  · exact ⟨by norm_num, le_trans (by norm_num) phi_facts.1⟩

/-- Least uniform bound for all three-job lists. -/
theorem three_sharp :
    IsLeast {c : ℝ | ∀ X Y Z, Valid X → Valid Y → Valid Z → has3 c X Y Z} 2 := by
  refine ⟨three_upper, ?_⟩
  intro c hc
  apply three_lower
  apply hc (1,1) (2,2) (4,3) <;> norm_num [Valid]

/-- Specific list with work 1,2,4 and weights 2,3,6. -/
theorem schedule236 : IsLeast {c : ℝ | has3 c (1,2) (2,3) (4,6)} (9/5) := by
  constructor
  · show has3 _ _ _ _
    right; right; right; left
    intro r hr htop
    unfold bill3
    split_ifs <;> refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> intros <;> norm_num at * <;> linarith
  · intro c hc
    change has3 _ _ _ _ at hc
    rcases hc with h|h|h|h|h|h
    · have t := (h 4 (by norm_num) (by norm_num)).2.2.1 (by norm_num)
      norm_num [bill3] at t
      linarith
    · have t := (h 2 (by norm_num) (by norm_num)).2.2.1 (by norm_num)
      norm_num [bill3] at t
      linarith
    · have t := (h 4 (by norm_num) (by norm_num)).2.2.1 (by norm_num)
      norm_num [bill3] at t
      linarith
    · have t := (h 3 (by norm_num) (by norm_num)).2.2.2.2.1 (by norm_num)
      norm_num [bill3] at t
      linarith
    · have t := (h 1 (by norm_num) (by norm_num)).2.1 (by norm_num)
      norm_num [bill3] at t
      linarith
    · have t := (h 1 (by norm_num) (by norm_num)).2.2.1 (by norm_num)
      norm_num [bill3] at t
      linarith

/-- Four possible increasing bid subsequences ending at z.
    A segment's first threshold is its most expensive comparison. -/
def bids3 (c x y z : ℝ) : Prop :=
  z ≤ c*x ∨ (x ≤ c*x ∧ x+z ≤ c*y) ∨ (y ≤ c*x ∧ y+z ≤ c*z) ∨
    (x ≤ c*x ∧ x+y ≤ c*y ∧ x+y+z ≤ c*z)

theorem bidding236 : IsLeast {c : ℝ | bids3 c 2 3 6} (3/2) := by
  constructor
  · norm_num [bids3]
  · intro c hc
    change bids3 _ _ _ _ at hc
    rcases hc with h|⟨_,h⟩|⟨h,_⟩|⟨_,h,_⟩ <;> linarith

theorem bidding123 : IsLeast {c : ℝ | bids3 c 1 2 3} 2 := by
  constructor
  · norm_num [bids3]
  · intro c hc
    change bids3 _ _ _ _ at hc
    rcases hc with h|⟨_,h⟩|⟨h,_⟩|⟨_,_,h⟩ <;> linarith

def bids2 (c x y : ℝ) : Prop := y ≤ c*x ∨ (x ≤ c*x ∧ x+y ≤ c*y)

theorem bidding_two_sharp :
    IsLeast {c : ℝ | ∀ x y, 0 < x → x < y → bids2 c x y} phi := by
  obtain ⟨p,q⟩ := phi_facts
  constructor
  · intro x y hx _
    by_cases small : y ≤ phi*x
    · exact .inl small
    · have aux := mul_le_mul_of_nonneg_left (le_of_not_ge small) (sub_nonneg.mpr p)
      have eq : (phi-1)*(phi*x) = x := by rw [← mul_assoc, sub_mul, one_mul, q]; ring
      rw [eq] at aux
      exact .inr ⟨by linarith [mul_le_mul_of_nonneg_right p hx.le], by linarith⟩
  · intro c hc
    have strict : 1 < phi := by
      by_contra! h
      have he := le_antisymm h p
      rw [he] at q
      norm_num at q
    rcases hc 1 phi (by norm_num) strict with h|⟨_,h⟩
    · linarith
    · by_contra! bad
      have := mul_lt_mul_of_pos_right bad (show 0 < phi by linarith)
      linarith

theorem bidding_three_sharp :
    IsLeast {c : ℝ | ∀ x y z, 0 < x → x < y → y < z → bids3 c x y z} 2 := by
  constructor
  · intro x y z hx xy yz
    by_cases mid : y ≤ 2*x
    · exact .inr (.inr (.inl ⟨mid, by linarith⟩))
    by_cases big : x+y ≤ z
    · exact .inr (.inr (.inr ⟨by linarith, by linarith, by linarith⟩))
    · exact .inr (.inl ⟨by linarith, by linarith⟩)
  · intro c hc
    exact bidding123.2 (hc 1 2 3 (by norm_num) (by norm_num) (by norm_num))

end
end OneOrder.Small
#print axioms OneOrder.Small.phi_facts
#print axioms OneOrder.Small.two_sorted
#print axioms OneOrder.Small.two_upper
#print axioms OneOrder.Small.two_lower
#print axioms OneOrder.Small.three_sorted
#print axioms OneOrder.Small.has3_swap12
#print axioms OneOrder.Small.has3_swap23
#print axioms OneOrder.Small.three_upper
#print axioms OneOrder.Small.three_lower
#print axioms OneOrder.Small.two_sharp
#print axioms OneOrder.Small.three_sharp
#print axioms OneOrder.Small.schedule236
#print axioms OneOrder.Small.bidding236
#print axioms OneOrder.Small.bidding123
#print axioms OneOrder.Small.bidding_two_sharp
#print axioms OneOrder.Small.bidding_three_sharp
