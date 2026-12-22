module

public import C3c.Cond292.Defs
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Rational tangent certificate for the normalized covariance disk. -/
noncomputable section
open Real
namespace Cond292

def F (u v : ℝ) :=
  log (5 - 3*u + 4*v) - 2.565 * log 2 +
    0.855 * log (1+u) + 0.71 * log (1-u) +
    1.565 * log (1-v) + 0.71 * log (1+v)

private lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y + x / y - 1 := by
  have h := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h
  linarith

set_option maxHeartbeats 800000 in
private lemma tangentValue : F (-0.2371241) (-0.0563451) < -0.1114492 := by
  have h₁ : log 1.371497975 ≤ 0.315903556 := by
    have h := log_div_le_sum_range_add (x := 371497975/2371497975)
      (by norm_num) (by norm_num) 6
    norm_num [Finset.sum_range_succ] at h ⊢
    linarith
  have h₂ : log 0.7628759 ≤ -0.270659908 := by
    have h := sum_range_le_log_div (x := 2371241/17628759) (by norm_num) (by norm_num) 6
    rw [show (1 + 2371241/17628759 : ℝ) / (1 - 2371241/17628759) = (0.7628759)⁻¹ by norm_num,
      log_inv] at h
    norm_num [Finset.sum_range_succ] at h ⊢
    linarith
  have h₃ : log 1.2371241 ≤ 0.212789413 := by
    have h := log_div_le_sum_range_add (x := 2371241/22371241) (by norm_num) (by norm_num) 5
    norm_num [Finset.sum_range_succ] at h ⊢
    linarith
  have h₄ : log 1.0563451 ≤ 0.054814932 := by
    have h := log_div_le_sum_range_add (x := 563451/20563451) (by norm_num) (by norm_num) 4
    norm_num [Finset.sum_range_succ] at h ⊢
    linarith
  have h₅ : log 0.9436549 ≤ -0.057994751 := by
    have h := sum_range_le_log_div (x := 563451/19436549) (by norm_num) (by norm_num) 4
    rw [show (1 + 563451/19436549 : ℝ) / (1 - 563451/19436549) = (0.9436549)⁻¹ by norm_num,
      log_inv] at h
    norm_num [Finset.sum_range_succ] at h ⊢
    linarith
  have h := log_mul (show (2:ℝ)^2 ≠ 0 by norm_num) (show (1.371497975:ℝ) ≠ 0 by norm_num)
  rw [log_pow] at h
  unfold F
  norm_num at h h₁ h₂ h₃ h₄ h₅ ⊢
  linarith only [h, h₁, h₂, h₃, h₄, h₅, log_two_gt_d9]

lemma disk_positive {u v : ℝ} (h : u^2 + v^2 < 1) :
    0 < 1+u ∧ 0 < 1-u ∧ 0 < 1-v ∧ 0 < 1+v ∧ 0 < 5-3*u+4*v := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · nlinarith [sq_nonneg (u+1), sq_nonneg v]
  · nlinarith [sq_nonneg (u-1), sq_nonneg v]
  · nlinarith [sq_nonneg (v-1), sq_nonneg u]
  · nlinarith [sq_nonneg (v+1), sq_nonneg u]
  · nlinarith [sq_nonneg (5*u-3), sq_nonneg (5*v+4)]

theorem disk_bound {u v : ℝ} (h : u^2 + v^2 < 1) : F u v < -0.1114 := by
  obtain ⟨hs, ht, hp, hq, hd⟩ := disk_positive h
  have h₀ := tangentValue
  unfold F at h₀ ⊢
  norm_num at h₀
  linarith only [h₀, hs, ht, hp, hq,
    tangent hd (show (0:ℝ) < 54859919/10000000 by norm_num),
    tangent hs (show (0:ℝ) < 7628759/10000000 by norm_num),
    tangent ht (show (0:ℝ) < 12371241/10000000 by norm_num),
    tangent hp (show (0:ℝ) < 10563451/10000000 by norm_num),
    tangent hq (show (0:ℝ) < 9436549/10000000 by norm_num)]

lemma normalized_bound {u v : ℝ} (h : u^2 + v^2 < 1) :
    log (5 - 3*u + 4*v) + 2.42 * log (1-u^2-v^2) -
      weighted (log (1+u)) (log (1-u)) (log (2-2*v)) (log (2+2*v)) < -0.1114 := by
  obtain ⟨hs, ht, hp, hq, _⟩ := disk_positive h
  have hb := disk_bound h
  have hd := log_le_log (show 0 < 1-u^2-v^2 by linarith)
    (show 1-u^2-v^2 ≤ ((1+u)*(1-u))*((1-v)*(1+v)) by nlinarith [sq_nonneg (u*v)])
  rw [log_mul (mul_pos hs ht).ne' (mul_pos hp hq).ne', log_mul hs.ne' ht.ne',
    log_mul hp.ne' hq.ne'] at hd
  rw [show 2-2*v = 2*(1-v) by ring, show 2+2*v = 2*(1+v) by ring,
    log_mul (by norm_num) hp.ne', log_mul (by norm_num) hq.ne']
  unfold F at hb
  unfold weighted
  linarith

private lemma factored_bound (t u v : ℝ) (ht : 0 < t) (h : u^2 + v^2 < 1) :
    let C : Cov := ⟨t*(1+u), t*(1-u), -t*v⟩
    C.g dRow + 2.42 * C.gJ -
      weighted (C.g sRow) (C.g tRow) (C.g pRow) (C.g qRow) < -0.0557 := by
  obtain ⟨hs, hy, hp, hq, hd⟩ := disk_positive h
  have hdet : 0 < 1-u^2-v^2 := by linarith
  have h₀ : 0 < 2 * π * exp 1 := by positivity
  let C : Cov := ⟨t*(1+u), t*(1-u), -t*v⟩
  have hs' : C.quad sRow = t*(1+u) := by norm_num [Cov.quad, sRow, C]
  have ht' : C.quad tRow = t*(1-u) := by norm_num [Cov.quad, tRow, C]
  have hp' : C.quad pRow = t*(2-2*v) := by norm_num [Cov.quad, pRow, C]; ring
  have hq' : C.quad qRow = t*(2+2*v) := by norm_num [Cov.quad, qRow, C]; ring
  have hd' : C.quad dRow = t*(5-3*u+4*v) := by norm_num [Cov.quad, dRow, C]; ring
  have hj' : C.det = t^2*(1-u^2-v^2) := by simp only [Cov.det, C]; ring
  have aux (x : ℝ) (hx : 0 < x) :
      log (2 * π * exp 1 * (t*x)) = log (2 * π * exp 1) + (log t + log x) := by
    rw [log_mul h₀.ne' (mul_pos ht hx).ne', log_mul ht.ne' hx.ne']
  dsimp only [Cov.g, Cov.gJ]
  rw [hs', ht', hp', hq', hd', hj', aux _ hs, aux _ hy, aux _ hd,
    aux (2-2*v) (by linarith), aux (2+2*v) (by linarith),
    log_mul (pow_pos ht 2).ne' hdet.ne', log_pow]
  have hb := normalized_bound h
  unfold weighted at hb ⊢
  push_cast
  linarith only [hb]

/-- C6 in the original scale, with the common Gaussian entropy constant. -/
theorem gaussian_bound (C : Cov) (ha : 0 < C.a) (hb : 0 < C.b) (hd : 0 < C.det) :
    C.g dRow + 2.42 * C.gJ -
      weighted (C.g sRow) (C.g tRow) (C.g pRow) (C.g qRow) < -0.0557 := by
  let t := (C.a + C.b) / 2
  have ht : 0 < t := by unfold t; positivity
  let u := (C.a-C.b) / (2*t)
  let v := -C.c / t
  have h₁ : t*(1+u) = C.a := by unfold u; field_simp; unfold t; ring
  have h₂ : t*(1-u) = C.b := by unfold u; field_simp; unfold t; ring
  have h₃ : -t*v = C.c := by unfold v; field_simp
  have he : 1*t^2 - (u^2+v^2)*t^2 = C.det := by
    unfold Cov.det
    conv_rhs => rw [← h₁, ← h₂, ← h₃]
    ring
  have h : u^2+v^2 < 1 := lt_of_mul_lt_mul_right (by linarith only [he, hd]) (sq_nonneg t)
  have H := factored_bound t u v ht h
  rw [h₁, h₂, h₃] at H
  exact H

end Cond292
