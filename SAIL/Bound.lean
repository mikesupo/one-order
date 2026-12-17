import SAIL.Reach
/- The quantitative mathematical conclusion for actual jobs. -/
open Finset
namespace SAIL.J3
noncomputable section
variable {U : Jobs} {w a : ℕ → ℝ} {e : ℝ}
theorem small_prices (U : Jobs) (w a : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (re : 0 ≤ 4-e) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 < x → x ≤ 9*c → H U w a e x = 0 := by
  let F := insert (1:ℝ) ((U.powerset.image (mass w)).filter fun z => 0 < z)
  have fn : F.Nonempty := ⟨1,mem_insert_self _ _⟩
  let m := F.min' fn
  have mp : 0 < m := by
    rcases mem_insert.mp (show m ∈ F from min'_mem _ _) with eq|h
    · rw [eq]; norm_num
    · exact (mem_filter.mp h).2
  refine ⟨m/10,by positivity,?_⟩
  intro x hx le
  obtain ⟨Y,sub,pr,best⟩ := top_exists U w a hx.le
  have yz : mass w Y = 0 := by
    by_contra ne
    have mem : mass w Y ∈ F := mem_insert_of_mem (mem_filter.mpr
      ⟨mem_image_of_mem (mass w) (mem_powerset.mpr sub),lt_of_le_of_ne (mass_nn hw Y) (Ne.symm ne)⟩)
    have lim : m ≤ mass w Y := min'_le _ _ mem
    linarith
  have ok : Ready U w a e x Y := by
    refine ⟨sub,{Y},?_,?_,fun E s l => ⟨Y,mem_singleton_self _,best E s l,?_⟩⟩
    · intro B hb D hd
      rw [mem_singleton.mp hb,mem_singleton.mp hd]
      exact .inl Subset.rfl
    · intro B hb; rw [mem_singleton.mp hb]
    · rw [yz]; exact mul_nonneg re (mass_nn hw _)
  have lo := (lowerH ok).trans_eq yz
  obtain ⟨P,_,eq⟩ := attain (show H U w a e x < 10*x by linarith)
  exact le_antisymm lo (eq ▸ mass_nn hw P)

theorem full_chain (U : Jobs) (w a : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j)
    (k : ℕ) (hk : 8 ≤ k) (hn : U.card ≤ k^3)
    (he : 0 < e) (es : 144*(k:ℝ)^2*e = 1) :
    ∃ P, Ready U w a e (mass w U) P := by
  have kr : 8 ≤ (k:ℝ) := by exact_mod_cast hk
  have hs : e ≤ 1 := by
    have k2 : (64:ℝ) ≤ (k:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right k2 he.le]
  obtain ⟨c,cp,init⟩ := small_prices U w a hw (show 0 ≤ 4-e by linarith)
  let X := fun i : ℕ => stride e i * c
  let h := fun i => H U w a e (X i) / X i
  have xp : ∀ i, 0 < X i := by intro i; unfold X stride; positivity
  have geo : ∀ i d, X (i+d) = stride e d * X i := by
    intro i d; unfold X stride; rw [pow_add]; ring
  have norm : ∀ i, H U w a e (X i) = h i * X i :=
    fun i => (div_mul_cancel₀ _ (xp i).ne').symm
  by_contra no
  apply failure_impossible (exact_routes U w a hw ha he hs) hw ha k hk hn he es X h xp geo norm
  · intro d le i lt
    have g : stride e i ≤ stride e (d+d) :=
      pow_le_pow_right₀ (by linarith : 1 ≤ 1+2*e) (by omega)
    have eq : stride e (d+d) = (stride e d)^2 := by unfold stride; rw [pow_add,sq]
    have lim : stride e i ≤ 9 := by
      have l : 0 < stride e d := by unfold stride; positivity
      nlinarith
    unfold h
    rw [init _ (xp i) (mul_le_mul_of_nonneg_right lim cp.le),zero_div]
  · obtain ⟨N,large⟩ := exists_nat_gt (mass w U / (2*e*c))
    refine ⟨N,?_⟩
    intro i hi
    have u : mass w U < (i:ℝ)*(2*e*c) := (div_lt_iff₀ (by positivity : 0 < 2*e*c)).mp
      (large.trans_le (by exact_mod_cast hi))
    have lim : mass w U ≤ X i := by
      unfold X; nlinarith only [u,mul_le_mul_of_nonneg_right (stride_lo he i) cp.le,cp]
    by_contra! fail
    have low : H U w a e (X i) < 10*X i := by rw [norm]; nlinarith [xp i]
    obtain ⟨P,⟨s,L,chain,sub,v⟩,_⟩ := attain low
    exact no ⟨P,s,L,chain,sub,fun E b l => v E b (l.trans lim)⟩

def key (L : Finset Jobs) (j : ℕ) : Rank := toLex ((L.filter fun B => j ∈ B).card,j)

theorem key_order {L : Finset Jobs} (nest : Nested L) {B : Jobs} (hb : B ∈ L)
    {i j : ℕ} (hi : i ∈ B) (hj : j ∉ B) : key L j < key L i := by
  have sub : (L.filter fun D => j ∈ D) ⊆ (L.filter fun D => i ∈ D) := by
    intro D hd
    obtain ⟨hd,h⟩ := mem_filter.mp hd
    rcases nest B hb D hd with le|ge
    · exact mem_filter.mpr ⟨hd,le hi⟩
    · exact (hj (ge h)).elim
  have ss := (ssubset_iff_of_subset sub).mpr
    ⟨B,mem_filter.mpr ⟨hb,hi⟩,fun h => hj (mem_filter.mp h).2⟩
  exact Prod.Lex.lt_iff.mpr (.inl (card_lt_card ss))

theorem finite_jobs (U : Jobs) (w a : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (ha : ∀ j, 0 ≤ a j)
    (k : ℕ) (hk : 8 ≤ k) (hn : U.card ≤ k^3) (he : 0 < e) (es : 144*(k:ℝ)^2*e = 1) :
    ∃ r : ℕ → Rank, Function.Injective r ∧
    ∀ (c f : ℝ → ℝ), Monotone c → Monotone f → 0 ≤ f (c 0) →
    ∀ other : ℕ → ℕ, weighted U w (need U a r) (f ∘ c) ≤
      (4-e) * weighted U w (need U a other) (f ∘ c) := by
  obtain ⟨P,p,L,nest,sub,good⟩ := full_chain U w a hw ha k hk hn he es
  have kr : 8 ≤ (k:ℝ) := by exact_mod_cast hk
  have re : 1 ≤ 4-e := by
    have k2 : (64:ℝ) ≤ (k:ℝ)^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right k2 he.le]
  refine ⟨key L,fun i j eq => congrArg (fun v : Rank => (ofLex v).2) eq,?_⟩
  intro c f hc hf h0 other
  let X := need U a (key L)
  let Y := need U a other
  let T := insert (0:ℝ) (U.image X ∪ U.image Y)
  rw [← one_mul (weighted U w X (f ∘ c))]
  apply finite_layers U w hw 1 (4-e) re _ (hf.comp hc) h0 T X Y (mem_insert_self _ _)
  · exact fun j hj => ⟨mass_nn ha _,mem_insert_of_mem (mem_union_left _ (mem_image_of_mem X hj))⟩
  · exact fun j hj => ⟨mass_nn ha _,mem_insert_of_mem (mem_union_right _ (mem_image_of_mem Y hj))⟩
  · intro b hb
    have cv := waiting_covers U a (fun _ => b) ha (fun _ => hb) other 0
    obtain ⟨B,hb',ab,pb⟩ := good _ cv.1 (mass_mono hw cv.1)
    have lim : mass a (U \ B) ≤ b := by
      have eq := difference a ((sub _ hb').trans p)
      have c1 := cv.2
      dsimp only at c1
      linarith
    have ss : (U.filter fun j => b < X j) ⊆ B := by
      intro j hj
      by_contra h
      have t : (U.filter fun i => key L i ≤ key L j) ⊆ U \ B := by
        intro i hi
        obtain ⟨hU,le⟩ := mem_filter.mp hi
        exact mem_sdiff.mpr ⟨hU,fun inc => (not_lt_of_ge le) (key_order nest hb' inc h)⟩
      exact (not_lt_of_ge ((mass_mono ha t).trans lim)) (mem_filter.mp hj).2
    rw [one_mul]
    exact (mass_mono hw ss).trans pb

end
end SAIL.J3
#print axioms SAIL.J3.small_prices
#print axioms SAIL.J3.full_chain
#print axioms SAIL.J3.key_order
#print axioms SAIL.J3.finite_jobs
