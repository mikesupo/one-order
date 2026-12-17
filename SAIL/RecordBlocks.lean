import SAIL.Converse

/- Michael S. Moniz | S.A.I.L. | One Order, separate follow-up.
   Job i has work 2^i. The key is forward: larger ranks are read
   earlier in the reverse scan. Each block is named by its largest job. -/
open Finset
namespace SAIL.J3
noncomputable section

variable {n : ℕ} {w : ℕ → ℝ} {R : ℝ} {b : ℕ → ℕ}
variable {L : Type} [LinearOrder L]

def earlier (n : ℕ) (r : ℕ → L) (j : ℕ) : Jobs :=
  (range n).filter fun i => r j < r i

def affordable (n : ℕ) (w : ℕ → ℝ) (R : ℝ) (P : Jobs) (j : ℕ) : Prop :=
  ∀ E ⊆ range n, mass demand P < mass demand E → mass w (insert j P) ≤ R * mass w E

def allSteps (n : ℕ) (w : ℕ → ℝ) (R : ℝ) (r : ℕ → L) : Prop :=
  ∀ j ∈ range n, affordable n w R (earlier n r j) j

def leaders (n : ℕ) (b : ℕ → ℕ) : Prop :=
  ∀ i ∈ range n, i ≤ b i ∧ b i ∈ range n ∧ b (b i) = b i

def oldBlocks (n : ℕ) (b : ℕ → ℕ) (g : ℕ) : Jobs :=
  (range n).filter fun i => b i < g

def recordTests (n : ℕ) (w : ℕ → ℝ) (R : ℝ) (b : ℕ → ℕ) : Prop :=
  ∀ g ∈ range n, b g = g → affordable n w R (oldBlocks n b g) g

def blockOrder (n : ℕ) (b : ℕ → ℕ) (j : ℕ) : Rank := toLex (n - b j,j)

theorem block_unique (n : ℕ) (b : ℕ → ℕ) : Function.Injective (blockOrder n b) :=
  fun _ _ eq => congrArg (fun t : Rank => (ofLex t).2) eq

theorem block_prefix (hb : leaders n b) {i j : ℕ} (hi : i ∈ range n) (hj : j ∈ range n) :
    i ∈ earlier n (blockOrder n b) j ↔ b i < b j ∨ b i = b j ∧ j < i := by
  have a := mem_range.mp (hb i hi).2.1
  have c := mem_range.mp (hb j hj).2.1
  simp only [earlier,mem_filter,hi,true_and,blockOrder,Prod.Lex.lt_iff]
  change n - b j < n - b i ∨ n - b j = n - b i ∧ j < i ↔ _
  omega

theorem leaders_necessary (hb : leaders n b) (ok : allSteps n w R (blockOrder n b)) :
    recordTests n w R b := by
  intro g hg eq
  have same : earlier n (blockOrder n b) g = oldBlocks n b g := by
    ext i
    by_cases hi : i ∈ range n
    · rw [block_prefix hb hi hg,oldBlocks,mem_filter,eq]
      have le := (hb i hi).1
      exact ⟨fun h => ⟨hi,by omega⟩,fun h => Or.inl h.2⟩
    · simp [earlier,oldBlocks,hi]
  rw [← same]
  exact ok _ hg

theorem bit_gain {Q E : Jobs} {h : ℕ} (he : h ∈ E) (hq : h ∉ Q)
    (above : ∀ i ∈ Q, h < i → i ∈ E) : mass demand Q < mass demand E := by
  have hw : ∀ i, 0 ≤ demand i := by intro i; unfold demand; positivity
  have sub : Q \ E ⊆ range h := by
    intro i hi
    obtain ⟨iq,ne⟩ := mem_sdiff.mp hi
    have lt : ¬h < i := fun a => ne (above i iq a)
    have neq : i ≠ h := by rintro rfl; contradiction
    exact mem_range.mpr (by omega)
  have sub2 : ({h} : Jobs) ⊆ E \ Q := singleton_subset_iff.mpr (mem_sdiff.mpr ⟨he,hq⟩)
  have low := mass_mono hw sub2
  rw [show mass demand {h} = demand h by simp [mass]] at low
  have a := difference demand (show E ∩ Q ⊆ E from inter_subset_left)
  have c := difference demand (show E ∩ Q ⊆ Q from inter_subset_right)
  rw [show E \ (E ∩ Q) = E \ Q by ext; simp] at a
  rw [show Q \ (E ∩ Q) = Q \ E by ext; simp] at c
  linarith [mass_mono hw sub,demand_sum h]

/- Any comparator beating the entire block must pay at least 1/R
   of the full block prefix, by the next leader test. -/
theorem next_leader (hw : ∀ i, 0 ≤ w i) (hb : leaders n b) (ok : recordTests n w R b)
    (g : ℕ) {E : Jobs} (es : E ⊆ range n)
    (more : mass demand (oldBlocks n b (g+1)) < mass demand E) :
    mass w (oldBlocks n b (g+1)) ≤ R * mass w E := by
  let T := (range n).filter fun x => g < b x
  have ne : T.Nonempty := by
    by_contra bad
    apply (not_le.mpr more)
    apply mass_mono (by intro i; unfold demand; positivity)
    intro i hi
    exact mem_filter.mpr ⟨es hi,Nat.lt_succ_of_le (le_of_not_gt fun l =>
      bad ⟨i,mem_filter.mpr ⟨es hi,l⟩⟩)⟩
  obtain ⟨x,hx,minimal⟩ := exists_min_image T b ne
  obtain ⟨xn,gx⟩ := mem_filter.mp hx
  have eq : oldBlocks n b (b x) = oldBlocks n b (g+1) := by
    ext i
    simp only [oldBlocks,mem_filter]
    constructor
    · rintro ⟨hi,lt⟩
      exact ⟨hi,Nat.lt_succ_of_le (le_of_not_gt fun a =>
        (not_le.mpr lt) (minimal i (mem_filter.mpr ⟨hi,a⟩)))⟩
    · rintro ⟨hi,lt⟩
      exact ⟨hi,by omega⟩
  have good := ok (b x) (hb x xn).2.1 (hb x xn).2.2
  rw [eq] at good
  exact (mass_mono hw (subset_insert _ _)).trans (good E es more)

theorem sorted_steps (hw : ∀ i, 0 ≤ w i)
    (mono : ∀ i ∈ range n, ∀ j ∈ range n, i ≤ j → w i ≤ w j)
    (hr : 1 ≤ R) (hb : leaders n b) (ok : recordTests n w R b) :
    allSteps n w R (blockOrder n b) := by
  intro j hj E es better
  let K := earlier n (blockOrder n b) j
  let P := oldBlocks n b (b j)
  let Q := oldBlocks n b (b j + 1)
  obtain ⟨jg,gn,fixed⟩ := hb j hj
  have good := ok (b j) gn fixed
  have pk : P ⊆ K := by
    intro i hi
    obtain ⟨hn,l⟩ := mem_filter.mp hi
    exact (block_prefix hb hn hj).mpr (.inl l)
  have ck : ∀ i ∈ K \ P, j < i := by
    intro i hi
    obtain ⟨ik,ip⟩ := mem_sdiff.mp hi
    have inn := (mem_filter.mp ik).1
    exact ((block_prefix hb inn hj).mp ik).resolve_left (fun l => ip (mem_filter.mpr ⟨inn,l⟩)) |>.2
  have kq : insert j K ⊆ Q := by
    intro i hi
    rcases mem_insert.mp hi with eq|ik
    · subst i; exact mem_filter.mpr ⟨hj,Nat.lt_succ_self _⟩
    have inn := (mem_filter.mp ik).1
    have opts := (block_prefix hb inn hj).mp ik
    exact mem_filter.mpr ⟨inn,show b i < b j+1 by omega⟩
  obtain ⟨h,he,hk,above⟩ := higher_bit (P:=K) better
  by_cases high : j < h
  · have top : ∀ i ∈ Q, j < i → i ∈ K := by
      intro i hi ji
      obtain ⟨inn,lim⟩ := mem_filter.mp hi
      change b i < b j + 1 at lim
      exact (block_prefix hb inn hj).mpr (by omega)
    have greater : mass demand Q < mass demand E :=
      bit_gain he (fun hq => hk (top h hq high))
        (fun i hi l => above i (top i hi (high.trans l)) l)
    exact (mass_mono hw kq).trans (next_leader hw hb ok (b j) es greater)
  · let C := K \ P
    have ce : C ⊆ E := fun i hi => above _ (mem_sdiff.mp hi).1 (by have := ck i hi; omega)
    have ps : P ⊆ K := pk
    have ksum : mass demand C + mass demand P = mass demand K := difference _ ps
    have esum := difference demand ce
    have gt : mass demand P < mass demand (E \ C) := by
      change mass demand K < mass demand E at better
      linarith only [ksum,esum,better]
    have budget := good (E \ C) (sdiff_subset.trans es) gt
    have ng : b j ∉ P := by intro m; have a : b (b j) < b j := (mem_filter.mp m).2; omega
    have nj : j ∉ K := fun m => lt_irrefl (blockOrder n b j) (mem_filter.mp m).2
    have bill : mass w (insert (b j) P) = w (b j) + mass w P := sum_insert ng
    have billj : mass w (insert j K) = w j + mass w K := sum_insert nj
    have left : mass w C + mass w P = mass w K := difference _ pk
    have costC : mass w C ≤ R*mass w C := le_mul_of_one_le_left (mass_nn hw _) hr
    rw [← difference w ce]
    change mass w (insert (b j) P) ≤ R * mass w (E \ C) at budget
    change mass w (insert j K) ≤ _
    linarith only [bill,billj,left,costC,budget,mono j hj _ gn jg]

theorem record_test_iff (hw : ∀ i, 0 ≤ w i)
    (mono : ∀ i ∈ range n, ∀ j ∈ range n, i ≤ j → w i ≤ w j)
    (hr : 1 ≤ R) (hb : leaders n b) :
    allSteps n w R (blockOrder n b) ↔ recordTests n w R b :=
  ⟨leaders_necessary hb, sorted_steps hw mono hr hb⟩

def peak (n : ℕ) (r : ℕ → L) (i : ℕ) :=
  ((range n).filter fun x => r i ≤ r x).sup id

theorem peak_mem (r : ℕ → L) {j : ℕ} (hj : j ∈ range n) :
    peak n r j ∈ range n ∧ r j ≤ r (peak n r j) := by
  let T := (range n).filter fun x => r j ≤ r x
  have ne : T.Nonempty := ⟨j,mem_filter.mpr ⟨hj,le_rfl⟩⟩
  obtain ⟨i,hi,eq⟩ := exists_mem_eq_sup T ne id
  change T.sup id = i at eq
  change (T.sup id) ∈ range n ∧ r j ≤ r (T.sup id)
  rw [eq]
  exact mem_filter.mp hi

theorem peak_bound (r : ℕ → L) {i j : ℕ} (hi : i ∈ range n) (le : r j ≤ r i) :
    i ≤ peak n r j :=
  le_sup (f:=id) (mem_filter.mpr ⟨hi,le⟩)

theorem peak_leaders (n : ℕ) (r : ℕ → L) : leaders n (peak n r) := by
  intro i hi
  obtain ⟨pn,rp⟩ := peak_mem r hi
  obtain ⟨qn,rq⟩ := peak_mem r pn
  exact ⟨peak_bound r hi le_rfl,pn,le_antisymm (peak_bound r qn (rp.trans rq)) (peak_bound r pn le_rfl)⟩

theorem keep_records (r : ℕ → L) (ok : allSteps n w R r) :
    recordTests n w R (peak n r) := by
  intro g gn same
  have eq : oldBlocks n (peak n r) g = earlier n r g := by
    ext i
    simp only [earlier,oldBlocks,mem_filter]
    constructor
    · rintro ⟨hi,lt⟩
      exact ⟨hi,lt_of_not_ge fun ge => (not_le.mpr lt) (peak_bound r gn ge)⟩
    · rintro ⟨hi,gt⟩
      obtain ⟨pn,rp⟩ := peak_mem r hi
      have le := peak_bound r pn (gt.le.trans rp)
      rw [same] at le
      refine ⟨hi,lt_of_le_of_ne le ?_⟩
      intro bad
      rw [bad] at rp
      exact (not_le.mpr gt) rp
  rw [eq]
  exact ok g gn

theorem normalize_steps (hw : ∀ i, 0 ≤ w i)
    (mono : ∀ i ∈ range n, ∀ j ∈ range n, i ≤ j → w i ≤ w j)
    (hr : 1 ≤ R) (r : ℕ → L) (ok : allSteps n w R r) :
    allSteps n w R (blockOrder n (peak n r)) :=
  sorted_steps hw mono hr (peak_leaders n r) (keep_records r ok)

def robust (n : ℕ) (w : ℕ → ℝ) (R : ℝ) (r : ℕ → L) : Prop :=
  ∀ (c f : ℝ → ℝ), Monotone c → Monotone f → 0 ≤ f (c 0) →
  ∀ other : ℕ → ℕ, Set.InjOn other ↑(range n) →
    weighted (range n) w (need (range n) demand r) (f ∘ c) ≤
    R * weighted (range n) w (need (range n) demand other) (f ∘ c)

theorem steps_suffice (hw : ∀ i, 0 ≤ w i) (hr : 1 ≤ R) {r : ℕ → L}
    (inj : Set.InjOn r ↑(range n)) (ok : allSteps n w R r) : robust n w R r := by
  intro c f hc hf h0 other _
  let U := range n
  let X := need U demand r
  let Y := need U demand other
  let T := insert (0:ℝ) (U.image X ∪ U.image Y)
  have ha : ∀ i, 0 ≤ demand i := by intro i; unfold demand; positivity
  rw [← one_mul (weighted U w X (f ∘ c))]
  apply finite_layers U w hw 1 R hr _ (hf.comp hc) h0 T X Y (mem_insert_self _ _)
  · exact fun j hj => ⟨mass_nn ha _,mem_insert_of_mem (mem_union_left _ (mem_image_of_mem X hj))⟩
  · exact fun j hj => ⟨mass_nn ha _,mem_insert_of_mem (mem_union_right _ (mem_image_of_mem Y hj))⟩
  intro s hs
  rw [one_mul]
  let W := waiting U demand (fun _ => s) r 0
  let E := waiting U demand (fun _ => s) other 0
  change mass w W ≤ R * mass w E
  have cv := waiting_covers U demand (fun _ => s) ha (fun _ => hs) other 0
  by_cases ne : W.Nonempty
  · obtain ⟨j,hj,lo⟩ := exists_min_image W r ne
    obtain ⟨ju,jw⟩ := mem_filter.mp hj
    let P := earlier n r j
    have sub : W ⊆ insert j P := by
      intro i hi
      obtain ⟨iu,_⟩ := mem_filter.mp hi
      rcases (lo i hi).eq_or_lt with eq|lt
      · exact mem_insert.mpr (.inl (inj ju iu eq).symm)
      · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨iu,lt⟩))
    have eq : mass demand (U \ P) + mass demand P = mass demand U :=
      difference _ (filter_subset _ _)
    have comp : U \ P = U.filter fun i => r i ≤ r j := by
      ext i; simp [P,earlier,U]; tauto
    rw [comp] at eq
    change s < mass demand (U.filter fun i => r i ≤ r j) at jw
    have cg : mass demand U ≤ s + mass demand E := cv.2
    have better : mass demand P < mass demand E := by linarith
    exact (mass_mono hw sub).trans (ok j ju E cv.1 better)
  · rw [not_nonempty_iff_eq_empty.mp ne,show mass w ∅ = 0 by simp [mass]]
    exact mul_nonneg (by linarith) (mass_nn hw _)

theorem one_cut (U : Jobs) (w X : ℕ → ℝ) (s : ℝ) :
    weighted U w X ((fun x => if s < x then (1:ℝ) else 0) ∘ id) =
    mass w (U.filter fun i => s < X i) := by
  simp [weighted,mass,sum_filter]

theorem steps_needed (hw : ∀ i, 0 ≤ w i) (hr : 1 ≤ R) {r : ℕ → L}
    (ok : robust n w R r) : allSteps n w R r := by
  intro j hj E es gt
  let U := range n
  let P := earlier n r j
  let s := mass demand (U \ E)
  let f := fun t : ℝ => if s < t then (1:ℝ) else 0
  let other := fun i : ℕ => if i ∈ E then n+i else i
  have ha : ∀ i, 0 ≤ demand i := by intro i; unfold demand; positivity
  have nn : 0 ≤ s := mass_nn ha _
  have nondec : Monotone f := by
    intro x y xy
    unfold f
    split <;> split <;> linarith
  have hz : 0 ≤ f (id 0) := by simp [f,not_lt.mpr nn]
  have inj : Set.InjOn other ↑U := by
    intro i hi k hk eq
    have a := mem_range.mp hi
    have c := mem_range.mp hk
    unfold other at eq
    split at eq <;> split at eq <;> omega
  have cmp := ok id f monotone_id nondec hz other inj
  unfold f at cmp
  rw [one_cut,one_cut] at cmp
  have gtj : s < need U demand r j := by
    have eq : U \ P = U.filter fun i => r i ≤ r j := by
      ext i; simp [P,earlier,U]; tauto
    have a : mass demand (U \ P) + mass demand P = mass demand U :=
      difference _ (filter_subset _ _)
    rw [eq] at a
    have c : s + mass demand E = mass demand U := difference _ es
    change mass demand P < mass demand E at gt
    unfold need
    linarith
  have left : insert j P ⊆ U.filter fun i => s < need U demand r i := by
    intro i hi
    rcases mem_insert.mp hi with eq|ip
    · subst i; exact mem_filter.mpr ⟨hj,gtj⟩
    obtain ⟨iu,le⟩ := mem_filter.mp ip
    refine mem_filter.mpr ⟨iu,gtj.trans_le (mass_mono ha ?_)⟩
    intro x hx
    obtain ⟨xu,xj⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨xu,xj.trans le.le⟩
  have right : (U.filter fun i => s < need U demand other i) ⊆ E := by
    intro i hi
    obtain ⟨iu,late⟩ := mem_filter.mp hi
    by_contra out
    apply (not_le.mpr late)
    apply mass_mono ha
    intro x hx
    obtain ⟨xu,le⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨xu,?_⟩
    intro xe
    simp only [other,if_pos xe,if_neg out] at le
    have lim := mem_range.mp iu
    omega
  exact (mass_mono hw left).trans
    (cmp.trans (mul_le_mul_of_nonneg_left (mass_mono hw right) (by linarith)))

theorem block_criterion (hw : ∀ i, 0 ≤ w i)
    (mono : ∀ i ∈ range n, ∀ j ∈ range n, i ≤ j → w i ≤ w j)
    (hr : 1 ≤ R) (hb : leaders n b) :
    robust n w R (blockOrder n b) ↔ recordTests n w R b :=
  ⟨fun h => leaders_necessary hb (steps_needed hw hr h),
   fun h => steps_suffice hw hr (block_unique n b).injOn (sorted_steps hw mono hr hb h)⟩

theorem normalize_order (hw : ∀ i, 0 ≤ w i)
    (mono : ∀ i ∈ range n, ∀ j ∈ range n, i ≤ j → w i ≤ w j)
    (hr : 1 ≤ R) (r : ℕ → L) (ok : robust n w R r) :
    robust n w R (blockOrder n (peak n r)) :=
  (block_criterion hw mono hr (peak_leaders n r)).2 (keep_records r (steps_needed hw hr ok))

end
end SAIL.J3
#print axioms SAIL.J3.block_unique
#print axioms SAIL.J3.block_prefix
#print axioms SAIL.J3.leaders_necessary
#print axioms SAIL.J3.bit_gain
#print axioms SAIL.J3.next_leader
#print axioms SAIL.J3.sorted_steps
#print axioms SAIL.J3.record_test_iff
#print axioms SAIL.J3.peak_mem
#print axioms SAIL.J3.peak_bound
#print axioms SAIL.J3.peak_leaders
#print axioms SAIL.J3.keep_records
#print axioms SAIL.J3.normalize_steps
#print axioms SAIL.J3.steps_suffice
#print axioms SAIL.J3.one_cut
#print axioms SAIL.J3.steps_needed
#print axioms SAIL.J3.block_criterion
#print axioms SAIL.J3.normalize_order
