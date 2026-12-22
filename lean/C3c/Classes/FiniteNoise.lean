module

public import C3c.Classes.Certificates
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! K8, comparison after the per-coordinate entropy estimates. The inputs
here are the bounds for the two axes, diagonals, target and joint. -/

@[expose] public section

noncomputable section
namespace C3c.Classes.FiniteNoise
open Real

def G (v : ℝ) := log₂ (2 * π * exp 1 * v) / 2

lemma scale {v k : ℝ} (hv : 0 < v) (hk : 0 < k) :
    G (k*v) = G v + log₂ k / 2 := by
  unfold G log₂
  rw [show 2 * π * exp 1 * (k*v) = (2 * π * exp 1 * v)*k by ring,
    log_mul (by positivity) hk.ne']
  ring

lemma increase {v δ : ℝ} (hv : 0 < v) (hd : 0 ≤ δ) :
    G (v+δ) ≤ G v + δ/v := by
  have ht := tangent (show 0 < v+δ by positivity) hv
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have hh : 1 ≤ 2 * log 2 := by linarith only [log2_bounds.1]
  rw [add_sub_cancel_left] at ht
  unfold G log₂
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) hv.ne']
  apply le_of_mul_le_mul_right _ h₂
  have he (x : ℝ) : x / log 2 / 2 * log 2 = x/2 := by field_simp
  rw [he,add_mul,he]
  linarith only [ht,mul_le_mul_of_nonneg_left hh (div_nonneg hd hv.le)]

lemma comparison {K r : ℝ} (hK : 0 < K) (hr : 2 ≤ r) (hr' : r ≤ 3) :
    let v := K/4
    G (5*v+1+1/12) + (r-1)*G (v+1/12) - r*(G (2*v)-1/(2*K)) ≤
      (log₂ 5-r)/2 + 4/K := by
  intro v
  have hv : 0 < v := by unfold v; positivity
  have h₁ := increase (show 0 < 5*v by positivity) (show (0:ℝ) ≤ 1+1/12 by norm_num)
  rw [scale hv (by norm_num), ← add_assoc,
    show (1+1/12)/(5*v) = 13/15/K by unfold v; field_simp; ring] at h₁
  have h₂ := increase hv (by norm_num : (0:ℝ) ≤ 1/12)
  rw [show 1/12/v = 1/3/K by unfold v; field_simp; ring] at h₂
  have hl : log₂ 2 = 1 := div_self (log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [scale hv (by norm_num : (0:ℝ)<2), hl, show 1/(2*K) = 1/2/K by ring]
  have hb : 13/15/K + (r-1)*(1/3/K) + r*(1/2/K) ≤ 4/K := by
    rw [← mul_div_assoc (r-1) (1/3) K, ← mul_div_assoc r (1/2) K, ← add_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [hr']) hK.le
  linarith only [h₁, mul_le_mul_of_nonneg_left h₂ (by linarith : 0 ≤ r-1), hb]

lemma log_five : log 5 ≤ 1.60944 := by
  have h : 0.22314 ≤ log (5/4) ∧ log (5/4) ≤ 0.223144 := by
    apply log_interval _ (1/9) _ _ 4 <;> norm_num [Finset.sum_range_succ]
  rw [log_div (by norm_num) (by norm_num),show (4:ℝ) = 2*2 by norm_num,
    log_mul (by norm_num) (by norm_num)] at h
  linarith only [h.2,log2_bounds.2]

lemma product_margin {K : ℝ} (hk : 2^20 ≤ K) :
    (log₂ 5-product.r)/2+4/K < -((3-product.r)/3*log₂ 3) := by
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have hu : 4/K ≤ 4/2^20 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hk
  refine lt_of_le_of_lt (add_le_add_right hu _) ?_
  unfold log₂
  norm_num [product,row]
  field_simp
  linarith only [log_five, log_three, logThreeHalves.2, log2_bounds.1, log2_bounds.2]

lemma product_noise {K h : ℝ} {Q : Profile} (hK : 2^20 ≤ K)
    (hs : Q.s = h) (ht : Q.t = h) (hj : Q.J = 2*h)
    (ha : h ≤ G (K/4+1/12))
    (hp : G (2*(K/4)) - 1/(2*K) ≤ Q.plus)
    (hm : G (2*(K/4)) - 1/(2*K) ≤ Q.minus)
    (hd : Q.D ≤ G (5*(K/4)+1+1/12)) :
    product.L Q < -((3-product.r)/3 * log₂ 3) := by
  have hw : 2 ≤ product.r ∧ product.r ≤ 3 := by norm_num [product,row]
  refine lt_of_le_of_lt ?_ (product_margin hK)
  refine le_trans ?_ (comparison (by linarith : 0 < K) hw.1 hw.2)
  norm_num [product,row,Weights.L] at hp hm ⊢
  linarith only [hs,ht,hj,ha,hp,hm,hd]

end C3c.Classes.FiniteNoise
