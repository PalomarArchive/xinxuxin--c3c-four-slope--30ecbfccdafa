module

public import C3c.Classes.Defs

/-! Finite entropy via fibre probabilities. Gluing two copies over a common
observable gives both submodularity and the coupling needed for Katz–Tao. -/

@[expose] public section

noncomputable section
namespace C3c.Classes.Law
open Real
open scoped Classical

variable {Ω A B C : Type} [Fintype Ω] (μ : Law Ω)

lemma mass_nonneg (X : Ω → A) (x : A) : 0 ≤ μ.mass X x := by
  apply Finset.sum_nonneg
  intro i _
  split
  · exact (μ.pos i).le
  · exact le_rfl

lemma mass_pos (X : Ω → A) (i : Ω) : 0 < μ.mass X (X i) := by
  apply Finset.sum_pos'
  · intro j _
    split
    · exact (μ.pos j).le
    · exact le_rfl
  · exact ⟨i, Finset.mem_univ _, by simpa using μ.pos i⟩

lemma mass_sum [Fintype A] (X : Ω → A) (f : A → ℝ) :
    ∑ x, μ.mass X x * f x = ∑ i, μ.p i * f (X i) := by
  simp only [mass, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

lemma total_mass [Fintype A] (X : Ω → A) : ∑ x, μ.mass X x = 1 := by
  simpa [μ.total] using μ.mass_sum X (fun _ => 1)

lemma H_eq [Fintype A] (X : Ω → A) :
    μ.H X = ∑ x, μ.mass X x * (-log₂ (μ.mass X x)) :=
  (μ.mass_sum X (fun x => -log₂ (μ.mass X x))).symm

lemma mono {X : Ω → A} {Y : Ω → B} (h : ∀ i j, Y i = Y j → X i = X j) :
    μ.H X ≤ μ.H Y := by
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (μ.pos i).le
  apply neg_le_neg
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num : (1 : ℝ) < 2)).le
  apply log_le_log (μ.mass_pos Y i)
  apply Finset.sum_le_sum
  intro j _
  by_cases e : Y j = Y i
  · simp [e, h j i e]
  · simp only [ite_eq_right e]
    split
    · exact (μ.pos j).le
    · exact le_rfl

lemma equiv {X : Ω → A} {Y : Ω → B} (h : ∀ i j, X i = X j ↔ Y i = Y j) :
    μ.H X = μ.H Y :=
  le_antisymm (μ.mono fun i j => (h i j).mpr) (μ.mono fun i j => (h i j).mp)

lemma gibbs [Fintype A] (X : Ω → A) (q : A → ℝ) (hn : ∀ x, 0 ≤ q x)
    (hp : ∀ i, 0 < q (X i)) (ht : ∑ x, q x = 1) :
    μ.H X ≤ ∑ i, μ.p i * (-log₂ (q (X i))) := by
  rw [H_eq, ← μ.mass_sum X (fun x => -log₂ (q x))]
  have hz : ∑ x, (q x - μ.mass X x) / log 2 = 0 := by
    simp only [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ht, μ.total_mass, sub_self, zero_mul]
  rw [← add_zero (∑ x, μ.mass X x * -log₂ (q x)), ← hz, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have h₂ := log_pos (by norm_num : (1 : ℝ) < 2)
  by_cases hx : ∃ i, X i = x
  · obtain ⟨i, rfl⟩ := hx
    have hm := μ.mass_pos X i
    have h := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (div_pos (hp i) hm)) hm.le
    rw [log_div (hp i).ne' hm.ne', sub_mul (_ / _) 1, div_mul_cancel₀ _ hm.ne'] at h
    unfold log₂
    field_simp
    linarith
  · have e : μ.mass X x = 0 := by simp [mass, show ∀ i, X i ≠ x from not_exists.mp hx]
    simp only [e, zero_mul, zero_add, sub_zero]
    exact div_nonneg (hn x) h₂.le

lemma H_le_card [Fintype A] [Nonempty A] (X : Ω → A) :
    μ.H X ≤ log₂ (Fintype.card A) := by
  have h : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have he := μ.gibbs X (fun _ => (Fintype.card A : ℝ)⁻¹)
    (fun _ => by positivity) (fun _ => by positivity) (by simp [h.ne'])
  simpa [log₂, log_inv, neg_div, ← Finset.sum_mul, μ.total] using he

abbrev Join (Z : Ω → C) := {ij : Ω × Ω // Z ij.1 = Z ij.2}

variable (Z : Ω → C)

lemma join_sum (f : Ω → Ω → ℝ) :
    (∑ t : Join Z, f t.val.1 t.val.2) =
      ∑ i, ∑ j, if Z j = Z i then f i j else 0 := by
  let s := Finset.univ.filter (fun t : Ω × Ω => Z t.1 = Z t.2)
  rw [← Finset.sum_subtype (p := fun t : Ω × Ω => Z t.1 = Z t.2) s
    (by simp [s]) (fun t => f t.1 t.2)]
  simp only [s, Finset.sum_filter, Fintype.sum_prod_type]
  simp [eq_comm]

lemma join_left (f : Ω → ℝ) :
    (∑ t : Join Z, μ.p t.val.1 * μ.p t.val.2 / μ.mass Z (Z t.val.1) * f t.val.1) =
      ∑ i, μ.p i * f i := by
  rw [join_sum Z (fun i j => μ.p i * μ.p j / μ.mass Z (Z i) * f i)]
  apply Finset.sum_congr rfl
  intro i _
  have h := (μ.mass_pos Z i).ne'
  calc
    _ = μ.p i * μ.mass Z (Z i) * (μ.mass Z (Z i))⁻¹ * f i := by
      conv_rhs => lhs; lhs; rhs; unfold mass
      simp only [Finset.mul_sum, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul,
        div_eq_mul_inv]
    _ = _ := by rw [mul_inv_cancel_right₀ h]

def glue : Law (Join Z) where
  p t := μ.p t.val.1 * μ.p t.val.2 / μ.mass Z (Z t.val.1)
  pos t := div_pos (mul_pos (μ.pos _) (μ.pos _)) (μ.mass_pos _ _)
  total := by simpa [μ.total] using μ.join_left Z (fun _ => 1)

lemma join_right (f : Ω → ℝ) :
    (∑ t : Join Z, (μ.glue Z).p t * f t.val.2) = ∑ i, μ.p i * f i := by
  let e : Join Z ≃ Join Z :=
    ⟨fun t => ⟨t.val.swap, t.property.symm⟩, fun t => ⟨t.val.swap, t.property.symm⟩,
      fun _ => rfl, fun _ => rfl⟩
  rw [← μ.join_left Z f]
  apply Fintype.sum_equiv e
  intro t
  simp only [e, glue, Equiv.coe_fn_mk, Prod.fst_swap, Prod.snd_swap, t.property, mul_comm]

lemma glue_mass {X : Ω → A} {Y : Ω → B}
    (hX : ∀ i j, X i = X j → Z i = Z j) (hY : ∀ i j, Y i = Y j → Z i = Z j)
    (i j : Ω) (hij : Z i = Z j) :
    (μ.glue Z).mass (fun t => (X t.val.1, Y t.val.2)) (X i, Y j) =
      μ.mass X (X i) * μ.mass Y (Y j) / μ.mass Z (Z i) := by
  let f := fun l k => if X l = X i ∧ Y k = Y j then μ.p l * μ.p k / μ.mass Z (Z l) else 0
  trans ∑ t : Join Z, f t.val.1 t.val.2
  · simp [mass, f, glue]
  rw [join_sum Z f]
  unfold f mass
  simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  by_cases hx : X l = X i
  · by_cases hy : Y k = Y j
    · simp [hx, hy, hX l i hx, hY k j hy, hij]
    · simp [hy]
  · simp [hx]

lemma glue_left (X : Ω → A) : (μ.glue Z).H (fun t => X t.val.1) = μ.H X := by
  have h (x : A) : (μ.glue Z).mass (fun t => X t.val.1) x = μ.mass X x := by
    simpa [mass, glue, mul_ite] using μ.join_left Z (fun i => if X i = x then 1 else 0)
  simp only [H, h]
  exact μ.join_left Z (fun i => -log₂ (μ.mass X (X i)))

lemma glue_right (X : Ω → A) : (μ.glue Z).H (fun t => X t.val.2) = μ.H X := by
  have h (x : A) : (μ.glue Z).mass (fun t => X t.val.2) x = μ.mass X x := by
    simpa [mass, mul_ite] using μ.join_right Z (fun i => if X i = x then 1 else 0)
  simp only [H, h]
  exact μ.join_right Z (fun i => -log₂ (μ.mass X (X i)))

lemma glue_H {X : Ω → A} {Y : Ω → B}
    (hX : ∀ i j, X i = X j → Z i = Z j) (hY : ∀ i j, Y i = Y j → Z i = Z j) :
    (μ.glue Z).H (fun t => (X t.val.1, Y t.val.2)) = μ.H X + μ.H Y - μ.H Z := by
  unfold H
  rw [← μ.join_left Z (fun i => -log₂ (μ.mass X (X i))),
    ← μ.join_right Z (fun i => -log₂ (μ.mass Y (Y i))),
    ← μ.join_left Z (fun i => -log₂ (μ.mass Z (Z i))),
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro t _
  rw [μ.glue_mass Z hX hY _ _ t.property]
  unfold log₂
  rw [log_div (mul_pos (μ.mass_pos X _) (μ.mass_pos Y _)).ne' (μ.mass_pos Z _).ne',
    log_mul (μ.mass_pos X _).ne' (μ.mass_pos Y _).ne']
  simp only [glue]
  ring

lemma submod [Fintype A] [Fintype B] {X : Ω → A} {Y : Ω → B}
    (hX : ∀ i j, X i = X j → Z i = Z j) (hY : ∀ i j, Y i = Y j → Z i = Z j) :
    μ.H (fun i => (X i, Y i)) + μ.H Z ≤ μ.H X + μ.H Y := by
  let W := fun t : Join Z => (X t.val.1, Y t.val.2)
  have h := μ.gibbs (fun i => (X i, Y i)) ((μ.glue Z).mass W)
    ((μ.glue Z).mass_nonneg W) (fun i => (μ.glue Z).mass_pos W ⟨(i,i), rfl⟩)
    ((μ.glue Z).total_mass W)
  apply le_sub_iff_add_le.mp
  refine h.trans ?_
  unfold H W
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [μ.glue_mass Z hX hY i i rfl]
  unfold log₂
  rw [log_div (mul_pos (μ.mass_pos X _) (μ.mass_pos Y _)).ne' (μ.mass_pos Z _).ne',
    log_mul (μ.mass_pos X _).ne' (μ.mass_pos Y _).ne']
  exact le_of_eq (by ring)

lemma subadd [Fintype A] [Fintype B] (X : Ω → A) (Y : Ω → B) :
    μ.H (fun i => (X i, Y i)) ≤ μ.H X + μ.H Y := by
  have h := μ.submod (fun _ => ()) (X := X) (Y := Y) (by simp) (by simp)
  have e : μ.H (fun _ => ()) = 0 := by simp [H, mass, μ.total, log₂]
  simpa [e] using h

lemma independent_H {X : Ω → A} {Y : Ω → B} (h : μ.indep X Y)
    {D E : Type} (f : A → D) (g : B → E) :
    μ.H (fun i => (f (X i), g (Y i))) = μ.H (f ∘ X) + μ.H (g ∘ Y) := by
  unfold H
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have he : μ.mass (fun j => (f (X j), g (Y j))) (f (X i), g (Y i)) =
      μ.mass (f ∘ X) ((f ∘ X) i) * μ.mass (g ∘ Y) ((g ∘ Y) i) := by
    simpa only [mass, Function.comp_apply, Prod.mk.injEq] using
      h (fun x => f x = f (X i)) (fun y => g y = g (Y i))
  rw [he]
  unfold log₂
  rw [log_mul (μ.mass_pos _ _).ne' (μ.mass_pos _ _).ne']
  ring

end C3c.Classes.Law
