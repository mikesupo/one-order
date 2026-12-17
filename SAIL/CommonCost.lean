import SAIL.Universal

/- S.A.I.L. / Michael S. Moniz
   A pointwise tail comparison implies the same comparison for every
   common monotone function on the finite set of prefix requirements.
   No integral, inverse-capacity continuity, or differentiability is used. -/
open Finset
namespace SAIL
noncomputable section

def tailWeight (U : Jobs) (w x : ℕ → ℝ) (b : ℝ) : ℝ :=
  mass w (U.filter fun j => b < x j)

def weighted (U : Jobs) (w x : ℕ → ℝ) (g : ℝ → ℝ) : ℝ :=
  ∑ j ∈ U, w j * g (x j)

theorem split_layer (U : Jobs) (w x : ℕ → ℝ) (g : ℝ → ℝ) (p z : ℝ)
    (top : ∀ j ∈ U, p < x j → x j = z) :
    weighted U w x g = weighted U w (fun j => min (x j) p) g +
      (g z - g p) * tailWeight U w x p := by
  unfold weighted tailWeight mass
  rw [sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  dsimp only
  by_cases lt : p < x j
  · rw [if_pos lt, min_eq_right lt.le, top j hj lt]
    ring
  · rw [if_neg lt, min_eq_left (le_of_not_gt lt), mul_zero, add_zero]

theorem finite_layers (U : Jobs) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (A B : ℝ) (hab : A ≤ B) (g : ℝ → ℝ) (hg : Monotone g) (hg0 : 0 ≤ g 0)
    (T : Finset ℝ) (x y : ℕ → ℝ) (h0 : 0 ∈ T)
    (hx : ∀ j ∈ U, 0 ≤ x j ∧ x j ∈ T) (hy : ∀ j ∈ U, 0 ≤ y j ∧ y j ∈ T)
    (comp : ∀ b, 0 ≤ b → A * tailWeight U w x b ≤ B * tailWeight U w y b) :
    A * weighted U w x g ≤ B * weighted U w y g := by
  induction T using Finset.strongInductionOn generalizing x y with
  | _ T ih =>
    obtain ⟨z,hz,hmax⟩ := exists_max_image T id ⟨0,h0⟩
    change ∀ v ∈ T, v ≤ z at hmax
    by_cases eq : z = 0
    · subst z
      unfold weighted
      rw [mul_sum,mul_sum]
      apply sum_le_sum
      intro j hj
      have ex := le_antisymm (hmax _ (hx j hj).2) (hx j hj).1
      have ey := le_antisymm (hmax _ (hy j hj).2) (hy j hj).1
      rw [ex,ey]
      exact mul_le_mul_of_nonneg_right hab (mul_nonneg (hw j) hg0)
    have hz0 : 0 ∈ T.erase z := mem_erase.mpr ⟨Ne.symm eq,h0⟩
    obtain ⟨p,hp,hpmax⟩ := exists_max_image (T.erase z) id ⟨0,hz0⟩
    change ∀ v ∈ T.erase z, v ≤ p at hpmax
    have p0 := hpmax 0 hz0
    have pz : p ≤ z := hmax _ (mem_erase.mp hp).2
    have top : ∀ v ∈ T, p < v → v = z := by
      intro v hv hlt
      by_contra hne
      exact (not_le_of_gt hlt) (hpmax _ (mem_erase.mpr ⟨hne,hv⟩))
    have cap (v : ℝ) (hv : 0 ≤ v ∧ v ∈ T) :
        0 ≤ min v p ∧ min v p ∈ T.erase z := by
      refine ⟨le_min hv.1 p0,?_⟩
      by_cases h : v ≤ p
      · rw [min_eq_left h]
        exact mem_erase.mpr ⟨ne_of_lt (h.trans_lt (lt_of_le_of_ne pz (mem_erase.mp hp).1)),hv.2⟩
      · rw [min_eq_right (le_of_not_ge h)]
        exact hp
    have capped : ∀ b, 0 ≤ b →
        A * tailWeight U w (fun j => min (x j) p) b ≤
        B * tailWeight U w (fun j => min (y j) p) b := by
      intro b hb
      by_cases lt : b < p
      · simpa [tailWeight,lt_min_iff,lt] using comp b hb
      · simp [tailWeight,lt_min_iff,lt,mass]
    have small := ih (T.erase z) (erase_ssubset hz) _ _ hz0
      (fun j hj => cap _ (hx j hj)) (fun j hj => cap _ (hy j hj)) capped
    rw [split_layer U w x g p z (fun j hj => top _ (hx j hj).2),
        split_layer U w y g p z (fun j hj => top _ (hy j hj).2),mul_add,mul_add]
    refine add_le_add small ?_
    rw [mul_left_comm A,mul_left_comm B]
    exact mul_le_mul_of_nonneg_left (comp p p0) (sub_nonneg.mpr (hg pz))

theorem common_cost {U : Jobs} {w a : ℕ → ℝ} {M : CoverFamily U w a}
    {P : ℕ → Jobs} {L : Type} [LinearOrder L] (h : follows M P)
    (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j) (hn : 0 < U.card)
    (g : ℝ → ℝ) (hg : Monotone g) (hg0 : 0 ≤ g 0) (r : ℕ → L) :
    2*scale U.card * weighted U w (need U a (priority P (U.card+1))) g ≤
    (8*scale U.card-1) * weighted U w (need U a r) g := by
  let x := need U a (priority P (U.card+1))
  let y := need U a r
  let T := insert (0:ℝ) (U.image x ∪ U.image y)
  have nh : 1 ≤ (U.card:ℝ) := by exact_mod_cast (show 1 ≤ U.card from hn)
  have ab : 2*scale U.card ≤ 8*scale U.card-1 := by unfold scale; nlinarith
  apply finite_layers U w hw _ _ ab g hg hg0 T x y (mem_insert_self _ _)
  · exact fun j hj => ⟨mass_nn ha _,mem_insert_of_mem (mem_union_left _ (mem_image_of_mem x hj))⟩
  · exact fun j hj => ⟨mass_nn ha _,mem_insert_of_mem (mem_union_right _ (mem_image_of_mem y hj))⟩
  · intro b hb
    exact trace_pointwise h hw ha hn (fun _ => b) (fun _ => hb) 0 r

theorem universal_cost (U : Jobs) (w a : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j)
    (ha : ∀ j, 0 ≤ a j) (hn : 0 < U.card) :
    let key := universalKey U w a hw
    Function.Injective key ∧
    ∀ (c f : ℝ → ℝ), Monotone c → Monotone f → 0 ≤ f (c 0) →
    ∀ other : ℕ → ℕ,
      2*scale U.card * weighted U w (need U a key) (f ∘ c) ≤
      (8*scale U.card-1) * weighted U w (need U a other) (f ∘ c) := by
  exact ⟨distinct_order _ _,fun c f hc hf h0 other =>
    common_cost (chain_ok (roundedFamily U w a hw) hw) hw ha hn
      _ (hf.comp hc) h0 other⟩

end
end SAIL

#print axioms SAIL.split_layer
#print axioms SAIL.finite_layers
#print axioms SAIL.common_cost
#print axioms SAIL.universal_cost
