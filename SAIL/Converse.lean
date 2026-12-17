import SAIL.Transfer

/- S.A.I.L. | Michael S. Moniz | Sufficient condition for the converse.
   In reverse, visit the bids increasingly and then the unused jobs decreasingly.
   A bid only needs to control the price step immediately to its right. -/
open Finset
namespace SAIL.J3
noncomputable section
variable {B P E : Jobs} {w : ℕ → ℝ} {R : ℝ} {n : ℕ}

def bidKey (n : ℕ) (B : Jobs) (j : ℕ) : ℕ :=
  if j ∈ B then 2*n-j else j

def Equipped (n : ℕ) (B : Jobs) (w : ℕ → ℝ) (R : ℝ) : Prop :=
  (∀ i < n, mass w (paid B i) ≤ R*w i) ∧
  ∀ i ∈ B, i+1 < n → R*(w (i+1)-w i) ≤ mass w (paid B i)

theorem bid_key_unique (n : ℕ) (B : Jobs) :
    Set.InjOn (bidKey n B) ↑(range n) := by
  intro i hi j hj eq
  have a := mem_range.mp hi
  have b := mem_range.mp hj
  unfold bidKey at eq
  split at eq <;> split at eq <;> omega

theorem local_steps (hw : ∀ i, 0 ≤ w i) (ok : ∀ i < n, mass w (paid B i) ≤ R*w i)
    (localBound : ∀ i ∈ B, i+1 < n → R*(w (i+1)-w i) ≤ w i) : Equipped n B w R := by
  refine ⟨ok,fun i hi hn => (localBound i hi hn).trans ?_⟩
  have ss : ({i} : Jobs) ⊆ paid B i := singleton_subset_iff.mpr
    (mem_filter.mpr ⟨hi,fun _ _ a => a⟩)
  simpa [mass] using mass_mono hw ss

theorem higher_bit (better : mass demand P < mass demand E) :
    ∃ h ∈ E, h ∉ P ∧ ∀ i ∈ P, h < i → i ∈ E := by
  have pos : ∀ i, 0 ≤ demand i := by intro i; unfold demand; positivity
  have ne : (E \ P).Nonempty := by
    by_contra bad
    exact (not_le.mpr better) (mass_mono pos fun i hi => by
      by_contra hm
      exact bad ⟨i,mem_sdiff.mpr ⟨hi,hm⟩⟩)
  obtain ⟨h,hh,top⟩ := exists_max_image (E \ P) id ne
  obtain ⟨he,hp⟩ := mem_sdiff.mp hh
  refine ⟨h,he,hp,?_⟩
  intro i hi lt
  by_contra out
  have sub : E \ P ⊆ range i := fun l hl => mem_range.mpr (lt_of_le_of_lt (top l hl) lt)
  have sub2 : ({i} : Jobs) ⊆ P \ E := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hi,out⟩)
  have low := mass_mono pos sub2
  rw [show mass demand {i} = demand i by simp [mass]] at low
  have a := difference demand (show E ∩ P ⊆ E from inter_subset_left)
  have b := difference demand (show E ∩ P ⊆ P from inter_subset_right)
  rw [show E \ (E ∩ P) = E \ P by ext; simp] at a
  rw [show P \ (E ∩ P) = P \ E by ext; simp] at b
  linarith [mass_mono pos sub,demand_sum i]

/- If T includes every selected index in [h,j), the payment at j is
   bounded by the comparator price at h plus the price of T, scaled by R. -/
theorem paid_budget (hw : ∀ i, 0 ≤ w i) (hr : 1 ≤ R) (ok : Equipped n B w R)
    (h : ℕ) (hn : h < n) (j : ℕ) (jn : j < n) (T : Jobs)
    (inc : ∀ b ∈ B, h ≤ b → b < j → b ∈ T) :
    mass w (paid B j) ≤ R*(w h + mass w T) := by
  have rp : 0 ≤ R := by linarith
  have early : ∀ i ≤ h, ∀ S : Jobs, mass w (paid B i) ≤ R*(w h + mass w S) := by
    intro i le S
    have sub : paid B i ⊆ paid B h := by
      intro x hx
      obtain ⟨xb,v⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨xb,fun l hl g => v l hl (le.trans g)⟩
    exact (mass_mono hw sub).trans ((ok.1 h hn).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mass_nn hw S)) rp))
  induction j generalizing T with
  | zero => exact early _ (Nat.zero_le h) _
  | succ j ih =>
    by_cases low : j+1 ≤ h
    · exact early _ low _
    by_cases bj : j ∈ B
    · have jt := inc j bj (by omega) (by omega)
      have prev := ih (by omega) (T.erase j) (fun b hb l g =>
        mem_erase.mpr ⟨g.ne,inc b hb l (by omega)⟩)
      have eq : mass w (T.erase j) + w j = mass w T := sum_erase_add _ _ jt
      rw [← eq]
      linarith only [prev,ok.1 (j+1) jn,ok.2 j bj jn]
    · have sub : paid B (j+1) ⊆ paid B j := by
        intro x hx
        obtain ⟨xb,v⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨xb,?_⟩
        intro l hl ge
        have ne : l ≠ j := by rintro rfl; contradiction
        exact v l hl (by omega)
      exact (mass_mono hw sub).trans (ih (by omega) T (fun b hb l g => inc b hb l (by omega)))

/- P consists of the jobs strictly after j in the forward order. -/
theorem converse_step (hw : ∀ i, 0 ≤ w i) (mono : ∀ i < n, ∀ l < n, i ≤ l → w i ≤ w l)
    (hr : 1 ≤ R) (sub : B ⊆ range n) (last : n-1 ∈ B) (ok : Equipped n B w R)
    (j : ℕ) (jn : j < n) (ps : P = (range n).filter fun i => bidKey n B j < bidKey n B i)
    (es : E ⊆ range n) (better : mass demand P < mass demand E) :
    mass w (insert j P) ≤ R * mass w E := by
  obtain ⟨h,he,hp,above⟩ := higher_bit better
  have hn := mem_range.mp (es he)
  have keyP : ∀ i, i ∈ P ↔ i < n ∧ bidKey n B j < bidKey n B i := by
    intro i; rw [ps,mem_filter,mem_range]
  let D := P.filter fun i => j < i
  have ds : D ⊆ E.erase h := by
    intro i hi
    obtain ⟨ip,lt⟩ := mem_filter.mp hi
    obtain ⟨inn,rr⟩ := (keyP i).mp ip
    have jb : j ∉ B := by
      intro jb
      simp only [bidKey,if_pos jb] at rr
      split at rr <;> omega
    have hh : h ≤ j := by
      by_contra! jl
      apply hp
      refine (keyP _).mpr ⟨hn,?_⟩
      simp only [bidKey,if_neg jb]
      split <;> omega
    exact mem_erase.mpr ⟨by omega,above i ip (by omega)⟩
  have inc : ∀ b ∈ B, h ≤ b → b < j → b ∈ E.erase h \ D := by
    intro b bb hb bj
    have bn := mem_range.mp (sub bb)
    have bp : b ∈ P := by
      refine (keyP _).mpr ⟨bn,?_⟩
      simp only [bidKey,if_pos bb]
      split <;> omega
    have ne : b ≠ h := fun eq => hp (eq ▸ bp)
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,above _ bp (by omega)⟩,
      fun m => (not_lt_of_ge bj.le) (mem_filter.mp m).2⟩
  have budget := paid_budget hw hr ok h hn j jn _ inc
  let A := B.filter fun i => j ≤ i
  have ne : A.Nonempty := ⟨n-1,mem_filter.mpr ⟨last,by omega⟩⟩
  let l := A.min' ne
  obtain ⟨lb,jl⟩ := mem_filter.mp (show l ∈ A from min'_mem _ _)
  have lp : l ∈ paid B j := mem_filter.mpr ⟨lb,fun i bi ji => min'_le _ _ (mem_filter.mpr ⟨bi,ji⟩)⟩
  have covered : P ⊆ ((paid B j).erase l ∪ D) := by
    intro i hi
    by_cases lt : j < i
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,lt⟩)
    obtain ⟨inn,rr⟩ := (keyP _).mp hi
    have ij : i < j := lt_of_le_of_ne (by omega) (by rintro rfl; exact lt_irrefl _ rr)
    have ib : i ∈ B := by
      by_contra no
      simp only [bidKey,if_neg no] at rr
      split at rr <;> omega
    exact mem_union_left _ (mem_erase.mpr ⟨by omega,mem_filter.mpr ⟨ib,fun _ _ hi => ij.le.trans hi⟩⟩)
  have pj : j ∉ P := fun mem => lt_irrefl _ ((keyP _).mp mem).2
  have pay : mass w ((paid B j).erase l) + w l = mass w (paid B j) := sum_erase_add _ _ lp
  have total : mass w (E.erase h) + w h = mass w E := sum_erase_add _ _ he
  have cutD := difference w ds
  have dcost : mass w D ≤ R * mass w D := le_mul_of_one_le_left (mass_nn hw D) hr
  have costs := (mass_mono hw covered).trans (mass_union hw _ _)
  have ji : mass w (insert j P) = w j + mass w P := sum_insert pj
  rw [← total,← cutD]
  linarith only [costs,ji,pay,mono j jn l (mem_range.mp (sub lb)) jl,budget,dcost]

theorem converse_cut (hw : ∀ i, 0 ≤ w i) (mono : ∀ i < n, ∀ l < n, i ≤ l → w i ≤ w l)
    (hr : 1 ≤ R) (sub : B ⊆ range n) (last : n-1 ∈ B) (ok : Equipped n B w R)
    (b : ℝ) (hb : 0 ≤ b) (other : ℕ → ℕ) :
    tailWeight (range n) w (need (range n) demand (bidKey n B)) b ≤
    R * tailWeight (range n) w (need (range n) demand other) b := by
  let U := range n
  let r := bidKey n B
  let W := waiting U demand (fun _ => b) r 0
  let G := waiting U demand (fun _ => b) other 0
  change mass w W ≤ R * mass w G
  have ha : ∀ i, 0 ≤ demand i := by intro i; unfold demand; positivity
  have cv := waiting_covers U demand (fun _ => b) ha (fun _ => hb) other 0
  by_cases ne : W.Nonempty
  · obtain ⟨j,hj,lo⟩ := exists_min_image W r ne
    obtain ⟨ju,jw⟩ := mem_filter.mp hj
    have jn := mem_range.mp ju
    let P := U.filter fun i => r j < r i
    have subW : W ⊆ insert j P := by
      intro i hi
      obtain ⟨iu,_⟩ := mem_filter.mp hi
      rcases (lo i hi).eq_or_lt with eq|lt
      · exact mem_insert.mpr (.inl (bid_key_unique n B ju iu eq).symm)
      · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨iu,lt⟩))
    have eq : mass demand (U \ P) + mass demand P = mass demand U :=
      difference _ (filter_subset _ _)
    have comp : U \ P = U.filter fun i => r i ≤ r j := by
      ext i; simp [P]; tauto
    rw [comp] at eq
    change b < mass demand (U.filter fun i => r i ≤ r j) at jw
    have cg : mass demand U ≤ b + mass demand G := cv.2
    have better : mass demand P < mass demand G := by linarith
    exact (mass_mono hw subW).trans (converse_step hw mono hr sub last ok j jn rfl cv.1 better)
  · rw [not_nonempty_iff_eq_empty.mp ne,show mass w ∅ = 0 by simp [mass]]
    exact mul_nonneg (by linarith) (mass_nn hw _)

theorem bid_schedule (hw : ∀ i, 0 ≤ w i) (mono : ∀ i < n, ∀ l < n, i ≤ l → w i ≤ w l)
    (hr : 1 ≤ R) (sub : B ⊆ range n) (last : n-1 ∈ B) (ok : Equipped n B w R)
    (c f : ℝ → ℝ) (hc : Monotone c) (hf : Monotone f) (h0 : 0 ≤ f (c 0))
    (other : ℕ → ℕ) :
    weighted (range n) w (need (range n) demand (bidKey n B)) (f ∘ c) ≤
      R * weighted (range n) w (need (range n) demand other) (f ∘ c) := by
  let U := range n
  let X := need U demand (bidKey n B)
  let Y := need U demand other
  let T := insert (0:ℝ) (U.image X ∪ U.image Y)
  have ha : ∀ i, 0 ≤ demand i := by intro i; unfold demand; positivity
  rw [← one_mul (weighted U w X (f ∘ c))]
  apply finite_layers U w hw 1 R hr _ (hf.comp hc) h0 T X Y (mem_insert_self _ _)
  · exact fun j hj => ⟨mass_nn ha _,mem_insert_of_mem (mem_union_left _ (mem_image_of_mem X hj))⟩
  · exact fun j hj => ⟨mass_nn ha _,mem_insert_of_mem (mem_union_right _ (mem_image_of_mem Y hj))⟩
  · intro b hb
    rw [one_mul]
    exact converse_cut hw mono hr sub last ok b hb other

end
end SAIL.J3
#print axioms SAIL.J3.bid_key_unique
#print axioms SAIL.J3.local_steps
#print axioms SAIL.J3.higher_bit
#print axioms SAIL.J3.paid_budget
#print axioms SAIL.J3.converse_step
#print axioms SAIL.J3.converse_cut
#print axioms SAIL.J3.bid_schedule
