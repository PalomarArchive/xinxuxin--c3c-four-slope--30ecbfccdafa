module

public import C3c.Lower.Certificate
public import C3c.Lower.Phi

@[expose] public section

/-! A strict margin is stable under one-sided profile errors. In particular
there is no need to assert that the entropy of the projected sum tends to
its upper bound. Translation and scaling are removed before taking limits. -/
namespace C3c.Lower
open Mixed Filter Topology

theorem phi_gt {M D J z : ℝ} (hd : 0 < M+D-J) :
    z < Φ M D J ↔ z*M < (2-z)*D + (z-1)*J := by
  unfold Φ
  rw [lt_div_iff₀ hd]
  constructor <;> intro <;> linarith

theorem margin_implies_rate {M D J z : ℝ} (hz : 1 < z) (hz' : z < 2)
    (hj : J ≤ 2*M) (h : z*M < (2-z)*D + (z-1)*J) : M < D ∧ z < Φ M D J := by
  have hd : M < D := by
    by_contra! h'
    linarith [mul_le_mul_of_nonneg_left hj (by linarith : 0 ≤ z-1),
      mul_le_mul_of_nonneg_left h' (by linarith : 0 ≤ 2-z)]
  exact ⟨hd,(phi_gt (by linarith : 0 < M+D-J)).mpr h⟩

theorem margin_transfer {M D J z m y j n g : ℝ}
    (hz : 1 < z) (hz' : z < 2) (hn : 0 < n)
    (h : z*m < (2-z)*y + (z-1)*j)
    (hm : M ≤ n*m+g) (hy : n*y+g ≤ D) (hl : n*j+2*g ≤ J) (hj : J ≤ 2*M) :
    M < D ∧ z < Φ M D J := by
  apply margin_implies_rate hz hz' hj
  linarith [mul_lt_mul_of_pos_left h hn, mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ z),
    mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ 2-z),
    mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ z-1)]

theorem mixed_margin :
    ∃ z : ℝ, c₁ < z ∧ 1 < z ∧ z < 2 ∧
      z*mixed.M < (2-z)*mixed.D + (z-1)*mixed.J := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := certificate
  obtain ⟨z,hz,hz'⟩ := exists_between h₃
  refine ⟨z,hz, lt_trans ?_ hz, lt_trans hz' (lt_trans h₄ ?_),
    (phi_gt (by linarith : 0 < mixed.M+mixed.D-mixed.J)).mp hz'⟩
  · norm_num [c₁]
  · norm_num

theorem normalize {m y j M D J n g : ℕ → ℝ}
    (hm : Tendsto m atTop (𝓝 mixed.M))
    (hy : Tendsto y atTop (𝓝 mixed.D))
    (hl : Tendsto j atTop (𝓝 mixed.J))
    (h : ∀ᶠ i in atTop, 0 < n i ∧ M i ≤ n i*m i+g i ∧ n i*y i+g i ≤ D i ∧
      n i*j i+2*g i ≤ J i ∧ J i ≤ 2*M i) :
    ∃ z : ℝ, c₁ < z ∧ ∀ᶠ i in atTop, M i < D i ∧ z < Φ (M i) (D i) (J i) := by
  obtain ⟨z,hz,h₁,h₂,h₃⟩ := mixed_margin
  refine ⟨z,hz,?_⟩
  have he := Tendsto.eventually_lt (hm.const_mul z)
    ((hy.const_mul (2-z)).add (hl.const_mul (z-1))) h₃
  filter_upwards [he,h] with i hi hi'
  exact margin_transfer h₁ h₂ hi'.1 hi hi'.2.1 hi'.2.2.1 hi'.2.2.2.1 hi'.2.2.2.2

end C3c.Lower
