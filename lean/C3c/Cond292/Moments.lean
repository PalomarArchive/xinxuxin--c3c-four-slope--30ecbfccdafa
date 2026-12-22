module

public import C3c.Cond292.Defs

@[expose] public section

/-! The common covariance controls the residual second moment of every
row, including the real regression row used in the joint bound. -/
noncomputable section
open Finset Real
namespace Cond292

def Cov.form (C : Cov) (a b : ℝ) := a^2*C.a + b^2*C.b + 2*a*b*C.c

namespace Law
variable {Ω : Type} [Fintype Ω] {L : ℕ} (hL : 0 < L)
  (μ : Law Ω) (m : Moduli L) (S T : Ω → Vec L)

def energy (a b : ℝ) :=
  ∑ j, μ.E fun i => (a * μ.center (scaled m S j) i + b * μ.center (scaled m T j) i)^2

lemma energy_nonneg (a b : ℝ) : 0 ≤ μ.energy m S T a b :=
  sum_nonneg fun _ _ => sum_nonneg fun i _ => mul_nonneg (μ.pos i).le (sq_nonneg _)

include hL

lemma sum_cov :
    (∑ j, μ.cov (scaled m S j) (scaled m T j)) = L * μ.avgCov m S T := by
  unfold avgCov
  exact (mul_div_cancel₀ _ (by exact_mod_cast hL.ne' : (L:ℝ) ≠ 0)).symm

lemma energy_eq (a b : ℝ) :
    μ.energy m S T a b + L*((a^2+b^2)/12) = L*(μ.sigma m S T).form a b := by
  have he (f g : Ω → ℝ) :
      (μ.E fun i => (a * μ.center f i + b * μ.center g i)^2) =
        a^2 * μ.cov f f + b^2 * μ.cov g g + 2*a*b * μ.cov f g := by
    simp only [cov, E, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  unfold energy
  simp only [he, sum_add_distrib, ← mul_sum, sum_cov hL, sigma, Cov.form]
  ring

lemma form_bound (a b : ℝ) (h : 1 ≤ a^2+b^2) :
    0 < (μ.sigma m S T).form a b ∧
    μ.energy m S T a b + L*(1/12:ℝ) ≤ L*(μ.sigma m S T).form a b := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have he := μ.energy_eq hL m S T a b
  have hb := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h
    (show (0:ℝ) ≤ 12 by norm_num)) hl.le
  refine ⟨pos_of_mul_pos_right ?_ hl.le, by linarith⟩
  linarith [μ.energy_nonneg m S T a b]

lemma sigma_a : 0 < (μ.sigma m S T).a := by
  simpa [Cov.form] using (μ.form_bound hL m S T 1 0 (by norm_num)).1

lemma sigma_b : 0 < (μ.sigma m S T).b := by
  simpa [Cov.form] using (μ.form_bound hL m S T 0 1 (by norm_num)).1

lemma regression :
    let C := μ.sigma m S T
    0 < C.det / C.a ∧ μ.energy m S T (-C.c / C.a) 1 + L*(1/12:ℝ) ≤ L*(C.det/C.a) := by
  let C := μ.sigma m S T
  have ha : 0 < C.a := μ.sigma_a hL m S T
  have he : C.form (-C.c / C.a) 1 = C.det / C.a := by
    unfold Cov.form Cov.det
    field_simp
    ring
  dsimp only
  rw [← he]
  exact μ.form_bound hL m S T _ _ (by nlinarith [sq_nonneg (-C.c / C.a)])

lemma sigma_det : 0 < (μ.sigma m S T).det :=
  by simpa only [zero_mul] using (lt_div_iff₀ (μ.sigma_a hL m S T)).mp (μ.regression hL m S T).1

end Law
end Cond292
