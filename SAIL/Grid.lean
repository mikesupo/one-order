import SAIL.Split
/- Common geometric grid and the two adjacent histories of a first failure. -/
open Finset
namespace SAIL.J3
noncomputable section

def stride (e : ℝ) (d : ℕ) : ℝ := (1+2*e)^d

theorem stride_step (e : ℝ) (d : ℕ) :
    stride e (d+1) = stride e d * (1+2*e) := pow_succ _ _

theorem stride_lo {e : ℝ} (he : 0 < e) (d : ℕ) :
    1 + 2*e*d ≤ stride e d := by
  induction d with
  | zero => simp [stride]
  | succ d ih =>
    rw [stride_step]
    push_cast
    nlinarith [mul_nonneg he.le (show 0 ≤ stride e d - 1 from by
      linarith [show 0 ≤ 2*e*d by positivity])]

theorem stride_hi {e : ℝ} (he : 0 < e) (d : ℕ) :
    (1 - 2*e*d) * stride e d ≤ 1 := by
  induction d with
  | zero => simp [stride]
  | succ d ih =>
    rw [stride_step]
    push_cast
    have u : 0 ≤ stride e d := by unfold stride; positivity
    nlinarith only [ih,show 0 ≤ 4 * e^2 * ((d:ℝ)+1) * stride e d by positivity]

theorem stride_gap {e : ℝ} (he : 0 < e) {d l : ℕ} (lt : d < l) (low : 2 ≤ stride e d) :
    stride e d + 4*e ≤ stride e l := by
  have hi : stride e (d+1) ≤ stride e l :=
    pow_le_pow_right₀ (by linarith : 1 ≤ 1+2*e) lt
  rw [stride_step] at hi
  nlinarith

-- With e = 1/(144 k²) there are k strides and at least 36 k² residues each.
theorem stride_window (k : ℕ) (hk : 8 ≤ k) {e : ℝ} (he : 0 < e)
    (es : 144 * (k:ℝ)^2 * e = 1) :
    ∃ b : ℕ, 36*k^2 ≤ b ∧ ∀ l : ℕ, l < k →
      2+48*e ≤ stride e (b+l) ∧ stride e (b+l) ≤ 2+12*k*e := by
  have kr : 8 ≤ (k:ℝ) := by exact_mod_cast hk
  have km : 0 < (k:ℝ)*e := by positivity
  have ek : 12*(k:ℝ)*e ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right kr km.le]
  have exist : ∃ d : ℕ, 2+48*e ≤ stride e d := by
    refine ⟨144*k^2+24,(le_trans ?_ (stride_lo he _))⟩
    push_cast
    nlinarith
  let b := Nat.find exist
  have hit : 2+48*e ≤ stride e b := Nat.find_spec exist
  have lb : 36*k^2 ≤ b := by
    by_contra! s
    have br : (b:ℝ) < 36*(k:ℝ)^2 := by exact_mod_cast s
    have hi : 1/2 ≤ 1-2*e*b := by nlinarith [mul_lt_mul_of_pos_right br he]
    nlinarith [stride_hi he b,mul_le_mul_of_nonneg_right hi
      (show 0 ≤ stride e b by linarith)]
  have ub : stride e b ≤ 2+54*e := by
    have bs : 0 < b := lt_of_lt_of_le (by have : 0 < k := (by omega); positivity) lb
    have less : stride e (b-1) < 2+48*e := lt_of_not_ge (Nat.find_min exist (by change b-1 < b; omega))
    have prev : stride e (b-1) ≤ 3 := by nlinarith
    have step := stride_step e (b-1)
    rw [Nat.sub_add_cancel bs] at step
    nlinarith [mul_le_mul_of_nonneg_right prev he.le]
  refine ⟨b,lb,fun l hl => ⟨hit.trans (pow_le_pow_right₀ (by linarith : 1 ≤ 1+2*e) (Nat.le_add_right b l)),?_⟩⟩
  have aux : ∀ j : ℕ, j < k → stride e (b+j) ≤ 2 + (54+6*(j:ℝ))*e := by
    intro j hj
    induction j with
    | zero => simpa
    | succ j ih =>
      have h := ih (by omega)
      have jr : (j:ℝ)+1 < k := by exact_mod_cast hj
      have prev : stride e (b+j) ≤ 3 := by nlinarith
      rw [← Nat.add_assoc,stride_step]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right prev he.le]
  have last := aux l hl
  have lr : (l:ℝ)+1 ≤ k := by exact_mod_cast hl
  nlinarith [mul_le_mul_of_nonneg_right lr he.le,mul_le_mul_of_nonneg_right kr he.le]

theorem first_bad (h : ℕ → ℝ) (r : ℝ) (d j : ℕ) (hj : j < d)
    (init : ∀ i < 2*d, h i ≤ r) (stop : ∃ N, ∀ i ≥ N, r < h i) :
    ∃ i, d ≤ i ∧ i % d = j ∧ h (i-d) ≤ r ∧ h i ≤ r ∧ r < h (i+d) := by
  obtain ⟨N,last⟩ := stop
  have pos : 0 < d := by omega
  have ex : ∃ m : ℕ, r < h (j+d*m) := by
    have g := Nat.mul_le_mul_right N (show 1 ≤ d by omega)
    exact ⟨N,last _ (by simpa using (le_trans g (Nat.le_add_left (d*N) j)))⟩
  let M := Nat.find ex
  have bad : r < h (j+d*M) := Nat.find_spec ex
  have lo : 2 ≤ M := by
    by_contra! hn
    have v := Nat.mul_le_mul_left d (show M ≤ 1 by omega)
    exact (not_lt_of_ge (init _ (by omega : j+d*M < 2*d))) bad
  let p := M-2
  have eq : M = p+2 := by unfold p; omega
  have good : ∀ a < M, h (j+d*a) ≤ r :=
    fun a ha => le_of_not_gt (Nat.find_min ex ha)
  refine ⟨j+d*(p+1),?_,?_,?_,good _ (by omega),?_⟩
  · rw [Nat.mul_add,Nat.mul_one]; omega
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hj]
  · rw [Nat.mul_add,Nat.mul_one,← Nat.add_assoc,Nat.add_sub_cancel]
    exact good _ (by omega)
  · rw [eq,show p+2 = (p+1)+1 by omega,Nat.mul_succ,← Nat.add_assoc] at bad
    exact bad

end
end SAIL.J3
#print axioms SAIL.J3.stride_step
#print axioms SAIL.J3.stride_lo
#print axioms SAIL.J3.stride_hi
#print axioms SAIL.J3.stride_gap
#print axioms SAIL.J3.stride_window
#print axioms SAIL.J3.first_bad
