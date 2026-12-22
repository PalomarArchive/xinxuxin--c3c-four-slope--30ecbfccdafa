module

public import C3c.Cond292.Disk
public import C3c.Cond292.Gaussian
public import C3c.Cond292.Rate

@[expose] public section

/-! Chain decomposition and the weighted sum in Theorem A. -/
namespace Cond292.Law
variable {Ω : Type} [Fintype Ω] {L : ℕ} (hL : 0 < L)
  (μ : Law Ω) (m : Moduli L) (S T : Ω → Vec L)

/-- C5. Chain decomposition, with the same moduli for all five rows. -/
lemma chains :
    let P := μ.profile S T
    let R := μ.resProfile m S T
    μ.quotient m S T sRow = P.s - R.s ∧
    μ.quotient m S T tRow = P.t - R.t ∧
    μ.quotient m S T pRow = P.p - R.p ∧
    μ.quotient m S T qRow = P.q - R.q ∧
    μ.quotient m S T dRow = P.d - R.d := by
  simp only [quotient, cond_map, resProfile, profile]
  norm_num [sRow, tRow, pRow, qRow, dRow, readout, Function.comp_def,
    two_smul, sub_eq_add_neg]
  exact ⟨rfl, rfl, rfl⟩

lemma sufficient (hs : μ.gap m S T sRow ≤ 0.00002 * L)
    (ht : μ.gap m S T tRow ≤ 0.00002 * L)
    (hp : μ.gap m S T pRow ≤ 0.00002 * L)
    (hq : μ.gap m S T qRow ≤ 0.00002 * L) : μ.A2 m S T := by
  unfold A2 loss weighted
  linarith

include hL

/-- C7. Parameterized inequality (6), prior to either smallness assumption. -/
theorem merge :
    let P := μ.profile S T
    P.d + 2.42*P.j - weighted P.s P.t P.p P.q ≤
      0.145 * μ.H (residue m ∘ S) - 0.0557 * L + μ.loss m S T := by
  let P := μ.profile S T
  let R := μ.resProfile m S T
  let C := μ.sigma m S T
  have hr : R.d + 2.42*R.j ≤ weighted R.s R.t R.p R.q + 0.145*R.s :=
    μ.residue_step (residue m ∘ S) (residue m ∘ T)
  have hg := gaussian_bound C (μ.sigma_a hL m S T) (μ.sigma_b hL m S T) (μ.sigma_det hL m S T)
  have hj : P.j - R.j ≤ L * C.gJ := μ.joint_bound hL m S T
  have hd : μ.quotient m S T dRow ≤ L*C.g dRow :=
    μ.quotient_bound hL m S T dRow (by norm_num [dRow])
  obtain ⟨hs, ht, hp, hq, hz⟩ := μ.chains m S T
  change P.d + 2.42*P.j - weighted P.s P.t P.p P.q ≤
    0.145 * R.s - 0.0557 * L + μ.loss m S T
  unfold loss gap
  rw [hs, ht, hp, hq]
  rw [hz] at hd
  unfold weighted at hr hg ⊢
  dsimp only [C,P,R] at hr hg hj hd ⊢
  linarith only [hr, hd, hj, mul_le_mul_of_nonneg_left hg.le (Nat.cast_nonneg (α := ℝ) L)]

theorem margin_of_A1_A2 (h₁ : μ.A1 m S) (h₂ : μ.A2 m S T) :
    (μ.profile S T).margin L := by
  have h := μ.merge hL m S T
  dsimp only at h
  unfold A1 at h₁
  unfold A2 at h₂
  unfold Profile.margin
  linarith only [h, h₁, h₂, Nat.cast_nonneg (α := ℝ) L]

end Cond292.Law
