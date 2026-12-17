import SAIL.Bound

/- From a hard price list for finite bidding to equally many jobs.
   Job sizes double. This is the record construction of Epstein et al.
   with general increasing positive prices, indexed from zero. -/
open Finset
namespace SAIL.J3
noncomputable section

def demand (i : ℕ) : ℝ := 2^i

theorem demand_sum (j : ℕ) : mass demand (range j) + 1 = demand j := by
  unfold mass demand
  induction j with
  | zero => simp
  | succ j ih => rw [sum_range_succ,pow_succ]; linarith

def paid (B : Jobs) (j : ℕ) := B.filter fun i => ∀ l ∈ B, j ≤ l → i ≤ l
def records (n : ℕ) (r : ℕ → ℕ) :=
  (range n).filter fun i => ∀ l ∈ range n, i < l → r l ≤ r i
def cut (n j : ℕ) := mass demand (range n) - demand j
def lastKey (j i : ℕ) : Rank := toLex (if i = j then 1 else 0,i)

theorem reverse_records (n : ℕ) (r : ℕ → ℕ) (j : ℕ) (hj : j ∈ range n) :
    paid (records n r) j ⊆ waiting (range n) demand (fun _ => cut n j) r 0 := by
  let T := (range n).filter fun i => j ≤ i
  have ne : T.Nonempty := ⟨j,mem_filter.mpr ⟨hj,le_rfl⟩⟩
  obtain ⟨k,hk,high⟩ := exists_max_image T r ne
  obtain ⟨kn,jk⟩ := mem_filter.mp hk
  have recK : k ∈ records n r :=
    mem_filter.mpr ⟨kn,fun l hl kl => high l (mem_filter.mpr ⟨hl,jk.trans kl.le⟩)⟩
  intro i hi
  obtain ⟨recI,small⟩ := mem_filter.mp hi
  have le : r k ≤ r i := by
    rcases (small k recK jk).eq_or_lt with eq|lt
    · rw [eq]
    · exact (mem_filter.mp recI).2 k kn lt
  let P := (range n).filter fun s => r s ≤ r i
  have sub : range n \ P ⊆ range j := by
    intro s hs
    obtain ⟨sn,ns⟩ := mem_sdiff.mp hs
    exact mem_range.mpr (lt_of_not_ge fun g =>
      ns (mem_filter.mpr ⟨sn,(high s (mem_filter.mpr ⟨sn,g⟩)).trans le⟩))
  have low := mass_mono (f := demand) (by intro s; unfold demand; positivity) sub
  have eq := difference demand (show P ⊆ range n from filter_subset _ _)
  refine mem_filter.mpr ⟨(mem_filter.mp recI).1,?_⟩
  change mass demand (range n) - demand j < mass demand P
  linarith [demand_sum j]

theorem singleton_last (n j : ℕ) (hj : j ∈ range n) :
    Function.Injective (lastKey j) ∧ 0 ≤ cut n j ∧
    waiting (range n) demand (fun _ => cut n j) (lastKey j) 0 ⊆ {j} := by
  have hw : ∀ i, 0 ≤ demand i := by intro i; unfold demand; positivity
  have eq : mass demand ((range n).erase j) + demand j = mass demand (range n) :=
    sum_erase_add _ _ hj
  refine ⟨fun i l h => congrArg (fun p : Rank => (ofLex p).2) h,?_,?_⟩
  · unfold cut; linarith [mass_nn hw ((range n).erase j)]
  intro i hi
  apply mem_singleton.mpr
  by_contra ne
  have sub : ((range n).filter fun s => lastKey j s ≤ lastKey j i) ⊆ (range n).erase j := by
    intro s hs
    obtain ⟨sn,h⟩ := mem_filter.mp hs
    refine mem_erase.mpr ⟨?_,sn⟩
    intro same
    subst s
    have lt : lastKey j i < lastKey j j := by
      apply Prod.Lex.lt_iff.mpr
      left
      change (if i = j then (1:ℕ) else 0) < (if j = j then (1:ℕ) else 0)
      simp [ne]
    exact (not_lt_of_ge h) lt
  have g := mass_mono hw sub
  have t := (mem_filter.mp hi).2
  change mass demand (range n) - demand j <
    mass demand ((range n).filter fun s => lastKey j s ≤ lastKey j i) at t
  linarith

theorem lower_transfer (n : ℕ) (hn : 0 < n) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (R : ℝ) (hr : 0 ≤ R)
    (hard : ∀ B ⊆ range n, n-1 ∈ B → ∃ j ∈ range n, R*w j < mass w (paid B j))
    (r : ℕ → ℕ) :
    ∃ j ∈ range n, Function.Injective (lastKey j) ∧ 0 ≤ cut n j ∧
      R * mass w (waiting (range n) demand (fun _ => cut n j) (lastKey j) 0) <
          mass w (waiting (range n) demand (fun _ => cut n j) r 0) := by
  have last : n-1 ∈ records n r := by
    apply mem_filter.mpr
    refine ⟨mem_range.mpr (by omega),?_⟩
    intro l hl lt
    rw [mem_range] at hl
    omega
  obtain ⟨j,hj,h⟩ := hard _ (filter_subset _ _) last
  obtain ⟨inj,pos,sub⟩ := singleton_last n j hj
  have le := mass_mono hw sub
  rw [show mass w {j} = w j by simp [mass]] at le
  exact ⟨j,hj,inj,pos,(mul_le_mul_of_nonneg_left le hr).trans_lt
    (h.trans_le (mass_mono hw (reverse_records n r j hj)))⟩

end
end SAIL.J3
#print axioms SAIL.J3.demand_sum
#print axioms SAIL.J3.reverse_records
#print axioms SAIL.J3.singleton_last
#print axioms SAIL.J3.lower_transfer
