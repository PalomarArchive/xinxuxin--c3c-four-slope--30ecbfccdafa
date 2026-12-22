module

public import C3c.Classes.Defs

/-! Global scalar estimates. Pair opposite log terms before taking a tangent.
For the excess row we also retain the determinant correction. -/

@[expose] public section

noncomputable section
namespace C3c.Classes
open Real

lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y + (x-y) / y := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  rw [sub_div, div_self hy.ne']
  linarith

lemma sides {x : ℝ} (h : x^2 < 1) : 0 < 1+x ∧ 0 < 1-x := by
  constructor <;> nlinarith [sq_nonneg (x+1), sq_nonneg (x-1)]

lemma log_pair {x X a b k : ℝ} (hx : x^2 < 1) (hX : X^2 < 1)
    (hk : 0 ≤ k) (ha : k ≤ a) (hb : k ≤ b) :
    a * log (1+x) + b * log (1-x) ≤
      a * log (1+X) + b * log (1-X) +
      (a/(1+X) - b/(1-X)) * (x-X) - k * (x-X)^2 := by
  obtain ⟨h₁,h₂⟩ := sides hx
  obtain ⟨h₃,h₄⟩ := sides hX
  have hz := tangent (mul_pos h₁ h₂) (mul_pos h₃ h₄)
  rw [log_mul h₁.ne' h₂.ne', log_mul h₃.ne' h₄.ne'] at hz
  have eq : ((1+x)*(1-x)-(1+X)*(1-X))/((1+X)*(1-X)) =
      (x-X)/(1+X) - (x-X)/(1-X) - (x-X)^2/((1+X)*(1-X)) := by
    field_simp
    ring
  have hq : (x-X)^2 ≤ (x-X)^2/((1+X)*(1-X)) := by
    apply (le_div_iff₀ (mul_pos h₃ h₄)).mpr
    exact mul_le_of_le_one_right (sq_nonneg _) (by nlinarith [sq_nonneg X])
  rw [eq] at hz
  have hA := mul_le_mul_of_nonneg_left (tangent h₁ h₃) (sub_nonneg.mpr ha)
  have hB := mul_le_mul_of_nonneg_left (tangent h₂ h₄) (sub_nonneg.mpr hb)
  simp only [div_eq_mul_inv] at hA hB hz hq ⊢
  linarith only [hA, hB, mul_le_mul_of_nonneg_left hz hk, mul_le_mul_of_nonneg_left hq hk]

def odds (x : ℝ) := x^2 / (1-x^2)
def slope (x : ℝ) := 2*x / (1-x^2)^2
def correction (u v : ℝ) := 1 - odds u * odds v

lemma odds_nonneg {x : ℝ} (hx : x^2 < 1) : 0 ≤ odds x :=
  div_nonneg (sq_nonneg x) (sub_nonneg.mpr hx.le)

lemma odds_tangent {x X : ℝ} (hx : x^2 < 1) (hX : X^2 < 1) :
    odds X + slope X * (x-X) ≤ odds x := by
  have h₁ := sub_pos.mpr hx
  have h₂ := sub_pos.mpr hX
  unfold odds slope
  field_simp
  linarith only [mul_nonneg (sq_nonneg (x-X)) h₁.le, sq_nonneg (x^2-X^2)]

lemma product_lower {x y a b s t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a+s ≤ x) (ht : b+t ≤ y) :
    a*b + b*s + a*t - (s^2+t^2)/2 ≤ x*y := by
  by_cases h : 0 ≤ a+s
  · linarith only [mul_le_mul_of_nonneg_left ht h, mul_le_mul_of_nonneg_right hs hy,
      sq_nonneg (s+t)]
  by_cases g : 0 ≤ b+t
  · linarith only [mul_le_mul_of_nonneg_right hs g, mul_le_mul_of_nonneg_left ht hx,
      sq_nonneg (s+t)]
  linarith only [mul_nonneg hx hy, mul_nonpos_of_nonneg_of_nonpos hb (le_of_not_ge h),
    mul_nonpos_of_nonneg_of_nonpos ha (le_of_not_ge g), mul_nonneg ha hb, sq_nonneg s, sq_nonneg t]

lemma correction_eq {u v : ℝ} (hu : u^2 < 1) (hv : v^2 < 1) :
    correction u v = (1-u^2-v^2) / ((1-u^2)*(1-v^2)) := by
  have h := sub_pos.mpr hu
  have g := sub_pos.mpr hv
  unfold correction odds
  field_simp
  ring

lemma correction_pos {u v : ℝ} (h : u^2 + v^2 < 1) : 0 < correction u v := by
  have hu : u^2 < 1 := by nlinarith
  have hv : v^2 < 1 := by nlinarith
  rw [correction_eq hu hv]
  exact div_pos (by linarith) (mul_pos (sub_pos.mpr hu) (sub_pos.mpr hv))

lemma log_correction {u v U V : ℝ} (h : u^2 + v^2 < 1) (H : U^2 + V^2 < 1) :
    log (correction u v) ≤ log (correction U V) +
      (-(odds V * slope U) * (u-U) - odds U * slope V * (v-V) +
      ((slope U * (u-U))^2 + (slope V * (v-V))^2)/2) / correction U V := by
  have hu : u^2 < 1 := by nlinarith
  have hv : v^2 < 1 := by nlinarith
  have hU : U^2 < 1 := by nlinarith
  have hV : V^2 < 1 := by nlinarith
  refine (tangent (correction_pos h) (correction_pos H)).trans ?_
  apply add_le_add_right
  apply div_le_div_of_nonneg_right _ (correction_pos H).le
  unfold correction
  linarith only [product_lower (odds_nonneg hu) (odds_nonneg hv) (odds_nonneg hU)
    (odds_nonneg hV) (odds_tangent hu hU) (odds_tangent hv hV)]

end C3c.Classes
