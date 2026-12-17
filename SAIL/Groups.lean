import SAIL.Margin

/- S.A.I.L. | Michael S. Moniz
   Cut k is just after k deliveries. Smaller indices are harder.
   The pivot is the least eligible cut, using all remaining estimates.
   No assumption about monotonicity of those estimates is used. -/
open Finset
namespace SAIL
noncomputable section
variable {J : Type} [DecidableEq J]

def mass (f : J → ℝ) (S : Finset J) : ℝ := ∑ i ∈ S, f i

omit [DecidableEq J] in
theorem mass_nn {f : J → ℝ} (h : ∀ i, 0 ≤ f i) (S : Finset J) :
    0 ≤ mass f S := sum_nonneg (fun j _ => h j)

omit [DecidableEq J] in
theorem mass_mono {f : J → ℝ} (h : ∀ i, 0 ≤ f i) {S T : Finset J} (sub : S ⊆ T) :
    mass f S ≤ mass f T := sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => h j)

theorem mass_union {f : J → ℝ} (h : ∀ i, 0 ≤ f i) (S T : Finset J) :
    mass f (S ∪ T) ≤ mass f S + mass f T := by
  have h1 := mass_nn h (S ∩ T)
  unfold mass at *
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right h1

def covers (U : Finset J) (a : J → ℝ) (A : ℕ → ℝ) (k : ℕ) (S : Finset J) : Prop :=
  S ⊆ U ∧ mass a U ≤ A k + mass a S

def scale (q : ℕ) : ℝ := (q:ℝ) * ((q:ℝ)+1)

structure Oracle (U : Finset J) (w a : J → ℝ) (A : ℕ → ℝ) (q : ℕ) (C : ℕ → Finset J) : Prop where
  valid : ∀ k < q, covers U a A k (C k)
  price : ∀ k < q, ∀ S, covers U a A k S →
    (4 * scale q) * mass w (C k) ≤ (4 * scale q + 1) * mass w S

def eligible (u : ℕ → ℝ) (b t i : ℕ) : Prop :=
  i < b ∧ ∀ j < b, ((t:ℝ)+1)*u i ≤ (2*(t:ℝ)+3)*u j

theorem pivot_exists (u : ℕ → ℝ) (b t : ℕ) (hb : 0 < b) (hu : ∀ i, 0 ≤ u i) :
    ∃ i, eligible u b t i := by
  obtain ⟨i, hi, mi⟩ := exists_min_image (range b) u ⟨0,mem_range.mpr hb⟩
  refine ⟨i, mem_range.mp hi, ?_⟩
  intro j hj
  exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) t]) (mi j (mem_range.mpr hj))
    (hu i) (by positivity)

def pivot (u : ℕ → ℝ) (b t : ℕ) (hb : 0 < b) (hu : ∀ i, 0 ≤ u i) : ℕ := by
  classical
  exact Nat.find (pivot_exists u b t hb hu)

theorem pivot_spec (u : ℕ → ℝ) (b t : ℕ) (hb : 0 < b) (hu : ∀ i, 0 ≤ u i) :
    eligible u b t (pivot u b t hb hu) ∧ ∀ i < pivot u b t hb hu, ¬ eligible u b t i := by
  classical
  exact ⟨Nat.find_spec (pivot_exists u b t hb hu),fun _ h => Nat.find_min (pivot_exists u b t hb hu) h⟩

def build (w : J → ℝ) (hw : ∀ j, 0 ≤ w j) (C : ℕ → Finset J)
    (b t : ℕ) (P : Finset J) : ℕ → Finset J :=
  if hb : 0 < b then
    let i := pivot (fun k => mass w (C k)) b t hb (fun k => mass_nn hw (C k))
    let R := P ∪ C i
    fun k => if k < i then build w hw C i (t+1) R k else R
  else fun _ => P
termination_by b
decreasing_by exact (pivot_spec _ b t hb _).1.1

structure Good (U : Finset J) (w a : J → ℝ) (A : ℕ → ℝ)
    (b : ℕ) (P : Finset J) (S : ℕ → Finset J) : Prop where
  inside : ∀ k < b, P ⊆ S k
  nested : ∀ k l, k ≤ l → l < b → S l ⊆ S k
  valid : ∀ k < b, covers U a A k (S k)
  price : ∀ k < b, ∀ E, covers U a A k E → mass w (S k) ≤ 4 * mass w E

theorem build_good {U : Finset J} {w a : J → ℝ} {A : ℕ → ℝ} {q : ℕ}
    {C : ℕ → Finset J} (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j)
    (hA : Monotone A) (o : Oracle U w a A q C)
    (b t : ℕ) (P : Finset J) (hs : P ⊆ U) (ht : 1 ≤ t) (hbt : b+t ≤ q+1)
    (hp : ∀ j < b, (t:ℝ)*mass w P ≤ (2*(t:ℝ)-1)*mass w (C j)) :
    Good U w a A b P (build w hw C b t P) := by
  induction b using Nat.strong_induction_on generalizing t P with
  | h b ih =>
    by_cases hb : 0 < b
    · let u := fun k => mass w (C k)
      let i := pivot u b t hb (fun k => mass_nn hw (C k))
      let R := P ∪ C i
      have hspec : eligible u b t i ∧ ∀ l < i, ¬ eligible u b t l :=
        pivot_spec u b t hb _
      have hi := hspec.1.1
      have hci := o.valid i (by omega)
      have hR : R ⊆ U := union_subset hs hci.1
      have htr : 1 ≤ (t:ℝ) := by exact_mod_cast ht
      have hsub : mass w R ≤ mass w P + u i := mass_union hw P (C i)
      have carry : ∀ j < i, ((t+1:ℕ):ℝ)*mass w R ≤ (2*((t+1:ℕ):ℝ)-1)*mass w (C j) := by
        intro j hj
        have bad : ¬ ∀ l < b, ((t:ℝ)+1)*u j ≤ (2*(t:ℝ)+3)*u l :=
          fun h => hspec.2 _ hj ⟨by omega, h⟩
        push_neg at bad
        obtain ⟨l, hl, hbad⟩ := bad
        rw [Nat.cast_add, Nat.cast_one]
        exact (mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ (t:ℝ)+1)).trans
          (carry_bound _ _ _ _ _ htr (mass_nn hw (C l)) (hp l hl) (hspec.1.2 l hl) hbad.le)
      have tail := ih i hi (t+1) R hR (by omega) (by omega) carry
      rw [build, dif_pos hb]
      change Good U w a A b P (fun k => if k < i then build w hw C i (t+1) R k else R)
      have pR : P ⊆ R := subset_union_left
      constructor
      · intro k _
        dsimp only
        split
        · exact pR.trans (tail.inside _ (by assumption))
        · exact pR
      · intro k l hkl hl
        dsimp only
        by_cases hk : k < i
        · rw [if_pos hk]
          split
          · exact tail.nested _ _ hkl (by assumption)
          · exact tail.inside k hk
        · rw [if_neg hk, if_neg (by omega : ¬ l < i)]
      · intro k hk
        dsimp only
        split
        · exact tail.valid _ (by assumption)
        · exact ⟨hR, hci.2.trans (add_le_add (hA (by omega : i ≤ k))
            (mass_mono ha (show C i ⊆ R from subset_union_right)))⟩
      · intro k hk E hE
        dsimp only
        split
        · exact tail.price _ (by assumption) E hE
        · have qt : (t:ℝ) ≤ q := by exact_mod_cast (by omega : t ≤ q)
          have t1 : 1 ≤ scale t := by
            unfold scale
            nlinarith
          have tq : scale t ≤ scale q :=
            mul_le_mul qt (by linarith) (by positivity) (by positivity)
          apply absorb_error _ _ _ _ _ t1 tq (mass_nn hw E) _ (o.price k (by omega) E hE)
          exact (mul_le_mul_of_nonneg_left hsub (by linarith : 0 ≤ scale t)).trans
            (group_bound _ _ _ _ htr (hp k hk) (hspec.1.2 k hk))
    · constructor
      · intro k hk; omega
      · intro k l _ hl; omega
      · intro k hk; omega
      · intro k hk; omega

end
end SAIL

#print axioms SAIL.mass_nn
#print axioms SAIL.mass_mono
#print axioms SAIL.mass_union
#print axioms SAIL.pivot_exists
#print axioms SAIL.pivot_spec
#print axioms SAIL.build_good
