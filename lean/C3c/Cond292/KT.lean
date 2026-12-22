module

public import C3c.Cond292.Entropy

@[expose] public section

/-! Conditional copies and the weighted Katz–Tao inequality. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Cond292.Law

variable {Ω A B : Type} [Fintype Ω] (μ : Law Ω) (X : Ω → A)

abbrev Copies (X : Ω → A) := {ij : Ω × Ω // X ij.1 = X ij.2}

def copyWeight (ij : Copies X) :=
  μ.w ij.val.1 * μ.w ij.val.2 / μ.mass X (X ij.val.1)

lemma copies_sum (f : Ω → Ω → ℝ) :
    ∑ ij : Copies X, μ.copyWeight X ij * f ij.val.1 ij.val.2 =
      ∑ i, ∑ j ∈ univ.filter (fun j => X j = X i),
        μ.w i * μ.w j / μ.mass X (X i) * f i j := by
  let F (ij : Ω × Ω) := μ.w ij.1 * μ.w ij.2 / μ.mass X (X ij.1) * f ij.1 ij.2
  have h := sum_subtype (F := inferInstanceAs (Fintype (Copies X))) (p := fun ij : Ω × Ω => X ij.1 = X ij.2)
    (univ.filter fun ij => X ij.1 = X ij.2) (by simp) F
  change (∑ ij : Copies X, F ij.val) = _
  rw [← h, sum_filter, Fintype.sum_prod_type]
  simp only [F, sum_filter]; simp [eq_comm]

lemma copy_left (f : Ω → ℝ) :
    ∑ ij : Copies X, μ.copyWeight X ij * f ij.val.1 = μ.E f := by
  rw [μ.copies_sum X (fun i _ => f i)]
  refine sum_congr rfl fun i _ => ?_
  simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum]
  change μ.w i * μ.mass X (X i) * (μ.mass X (X i))⁻¹ * f i = _
  rw [mul_inv_cancel_right₀ (μ.mass_pos X i).ne']

def copies : Law (Copies X) where
  w := μ.copyWeight X
  pos ij := div_pos (mul_pos (μ.pos _) (μ.pos _)) (μ.mass_pos X _)
  total := by simpa [E, μ.total] using μ.copy_left X (fun _ => 1)

def flipCopy : Copies X ≃ Copies X where
  toFun ij := ⟨ij.val.swap, ij.property.symm⟩
  invFun ij := ⟨ij.val.swap, ij.property.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma copy_right (f : Ω → ℝ) :
    (μ.copies X).E (fun ij => f ij.val.2) = μ.E f := by
  rw [← μ.copy_left X f]
  apply Fintype.sum_equiv (flipCopy X)
  intro ij
  change μ.w ij.val.1 * μ.w ij.val.2 / μ.mass X (X ij.val.1) * f ij.val.2 =
    μ.w ij.val.2 * μ.w ij.val.1 / μ.mass X (X ij.val.2) * f ij.val.2
  rw [ij.property, mul_comm (μ.w ij.val.1)]

lemma mass_E [DecidableEq B] (f : Ω → B) (b : B) :
    μ.mass f b = μ.E fun i => if f i = b then 1 else 0 := by
  rw [mass, sum_filter, E]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : f i = b <;> simp [h]

lemma H_transport {Ω' : Type} [Fintype Ω'] (ν : Law Ω') (p : Ω' → Ω)
    (hp : ∀ f : Ω → ℝ, ν.E (fun i => f (p i)) = μ.E f) (f : Ω → B) :
    ν.H (fun i => f (p i)) = μ.H f := by
  have hm (b : B) : ν.mass (fun i => f (p i)) b = μ.mass f b := by
    rw [ν.mass_E, μ.mass_E]
    exact hp (fun i => if f i = b then 1 else 0)
  simp only [H, hm]
  exact hp (fun i => -log (μ.mass f (f i)))

lemma copies_mass (f : Ω → B) (hf : ∀ i j, f i = f j → X i = X j) (z : Copies X) :
    (μ.copies X).mass (fun ij => (f ij.val.1, f ij.val.2)) (f z.val.1, f z.val.2) =
      μ.mass f (f z.val.1) * μ.mass f (f z.val.2) / μ.mass X (X z.val.1) := by
  rw [mass_E, E]
  change (∑ ij : Copies X, μ.copyWeight X ij *
    (if (f ij.val.1, f ij.val.2) = (f z.val.1, f z.val.2) then (1:ℝ) else 0)) = _
  rw [μ.copies_sum X (fun i j => if (f i, f j) = (f z.val.1, f z.val.2) then 1 else 0)]
  rw [show μ.mass f (f z.val.1) = ∑ i ∈ univ.filter (fun i => f i = f z.val.1), μ.w i from rfl,
    show μ.mass f (f z.val.2) = ∑ i ∈ univ.filter (fun i => f i = f z.val.2), μ.w i from rfl]
  simp only [div_eq_mul_inv, sum_mul]
  rw [sum_filter (fun i => f i = f z.val.1)]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : f i = f z.val.1
  · have hi' := hf i _ hi
    rw [ite_eq_left hi, hi', mul_sum, sum_mul]
    have he : (univ.filter (fun j => X j = X z.val.1)).filter (fun j => f j = f z.val.2) =
        univ.filter (fun j => f j = f z.val.2) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      exact fun h => (hf _ _ h).trans z.property.symm
    rw [← he, sum_filter (fun j => f j = f z.val.2)]
    simp [hi]
  · simp [hi]

lemma copies_entropy (f : Ω → B) (hf : ∀ i j, f i = f j → X i = X j) :
    (μ.copies X).H (fun ij => (f ij.val.1, f ij.val.2)) = 2 * μ.H f - μ.H X := by
  have he (ij : Copies X) :
      -log ((μ.copies X).mass (fun ij => (f ij.val.1, f ij.val.2))
        (f ij.val.1, f ij.val.2)) =
      -log (μ.mass f (f ij.val.1)) + -log (μ.mass f (f ij.val.2)) - -log (μ.mass X (X ij.val.1)) := by
    rw [μ.copies_mass X f hf ij, log_div (mul_pos (μ.mass_pos f _) (μ.mass_pos f _)).ne'
      (μ.mass_pos X _).ne', log_mul (μ.mass_pos f _).ne' (μ.mass_pos f _).ne']
    ring
  have left (g : Ω → ℝ) : (μ.copies X).E (fun ij => g ij.val.1) = μ.E g := μ.copy_left X g
  unfold H
  simp only [he]
  rw [E_sub, E_add, left (fun i => -log (μ.mass f (f i))),
    μ.copy_right X (fun i => -log (μ.mass f (f i))), left (fun i => -log (μ.mass X (X i)))]
  ring

variable {G : Type} [AddCommGroup G] (S T : Ω → G)

lemma target_le_joint : (μ.profile S T).d ≤ (μ.profile S T).j := by
  apply μ.H_le
  intro i j h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  simp [h₁, h₂]

/-- C1. Weighted Katz–Tao inequality in an arbitrary abelian group. -/
theorem weightedKT :
    let P := μ.profile S T
    P.d + 3*P.j ≤ 2*P.q + 2*P.t + 2*P.s + P.p := by
  let X := S - T
  let ν := μ.copies X
  let a : Copies X → Ω := fun z => z.val.1
  let b : Copies X → Ω := fun z => z.val.2
  let U i := (S i, T i)
  let V z := (U (a z), U (b z))
  let P := S + T
  let D := S - 2 • T
  let Q z := P (a z) - T (b z)
  have rel (z : Copies X) : S (a z) - T (a z) = S (b z) - T (b z) := z.property
  have hQ (z : Copies X) : Q z = 2 • S (a z) - S (b z) := by
    have h := rel z
    change S (a z) + T (a z) - T (b z) = _
    rw [two_nsmul]
    exact sub_eq_iff_eq_add.mpr (by
      rw [show T (a z) = S (a z) - (S (b z) - T (b z)) by rw [← h]; abel]
      abel)
  have hD (z : Copies X) : D (b z) = Q z - 2 • T (a z) := by
    change S (b z) - 2 • T (b z) = S (a z) + T (a z) - T (b z) - 2 • T (a z)
    rw [show S (b z) = S (a z) - T (a z) + T (b z) by rw [rel]; abel]
    abel
  have l (f : Ω → G) : ν.H (f ∘ a) = μ.H f :=
    μ.H_transport ν a (μ.copy_left X) f
  have r (f : Ω → G) : ν.H (f ∘ b) = μ.H f :=
    μ.H_transport ν b (μ.copy_right X) f
  have hj : ν.H (U ∘ b) = μ.H U := μ.H_transport ν b (μ.copy_right X) U
  have hv : ν.H V = 2 * μ.H U - μ.H X :=
    μ.copies_entropy X U (fun i j h => by
      obtain ⟨hs,ht⟩ := Prod.mk.inj h
      simp [X,hs,ht])
  have h₁ := ν.submod V (fun z => (S (a z), S (b z))) (fun z => (P (a z), T (b z))) Q
    (fun i j h => by
      obtain ⟨hs,ht⟩ := Prod.mk.inj h
      rw [hQ, hQ, hs, ht])
    (fun i j h => by
      obtain ⟨hs,ht⟩ := Prod.mk.inj h
      simp [Q, hs, ht])
    (fun i j h h' => by
      obtain ⟨hs,hs'⟩ := Prod.mk.inj h
      obtain ⟨hp,ht'⟩ := Prod.mk.inj h'
      change S (a i) + T (a i) = S (a j) + T (a j) at hp
      rw [hs] at hp
      simp [V, U, hs, hs', ht', add_left_cancel hp])
  have h₂ := ν.submod V (fun z => (Q z, T (a z))) (U ∘ b) (D ∘ b)
    (fun i j h => by
      obtain ⟨hq,ht⟩ := Prod.mk.inj h
      simp only [Function.comp_apply, hD, hq, ht])
    (fun i j h => by
      obtain ⟨hs,ht⟩ := Prod.mk.inj h
      simp [D, hs, ht])
    (fun i j h h' => by
      obtain ⟨hq,ht⟩ := Prod.mk.inj h
      obtain ⟨hs',ht'⟩ := Prod.mk.inj h'
      have hs : S (a i) = S (a j) := by
        have he := rel i
        rw [ht, hs', ht', ← rel j] at he
        exact sub_left_inj.mp he
      simp [V,U,hs,ht,hs',ht'])
  have h₃ := ν.joint_le (S ∘ a) (S ∘ b)
  have h₄ := ν.joint_le (P ∘ a) (T ∘ b)
  have h₅ := ν.joint_le Q (T ∘ a)
  rw [l, r] at h₃ h₄
  rw [l] at h₅
  rw [r, hj] at h₂
  change μ.H D + 3 * μ.H U ≤ 2 * μ.H X + 2 * μ.H T + 2 * μ.H S + μ.H P
  simp only [Function.comp_apply] at h₃ h₄ h₅
  linarith only [h₁, h₂, h₃, h₄, h₅, hv]

/-- C2. The only residue cost beyond the chosen weights is 0.145 H(S). -/
theorem residue_step :
    let P := μ.profile S T
    P.d + 2.42*P.j ≤ weighted P.s P.t P.p P.q + 0.145*P.s := by
  dsimp only [weighted]
  have h := μ.weightedKT S T
  dsimp only at h
  linarith only [h, μ.target_le_joint S T]

end Cond292.Law
