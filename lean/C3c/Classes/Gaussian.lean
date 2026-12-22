module

public import C3c.Classes.Tangent

/-! The scalar Gaussian functional in natural units and a sufficient
finite certificate for strict negativity with a specified residue cost. -/

@[expose] public section

noncomputable section
namespace C3c.Classes
open Real

def target (u v : ℝ) := 5-3*u+4*v

lemma target_pos {u v : ℝ} (h : u^2 + v^2 < 1) : 0 < target u v := by
  unfold target
  nlinarith [sq_nonneg (4*u+3*v), sq_nonneg (5-3*u+4*v)]

namespace Weights

def F (w : Weights) (u v : ℝ) :=
  log (target u v / 4) + (2-w.r) * log 2 +
  (w.r-w.a)*log (1+u) + (w.r-w.b)*log (1-u) +
  (w.r-w.c)*log (1-v) + (w.r-w.d)*log (1+v) + w.r * log (correction u v)

def du (w : Weights) (U V : ℝ) :=
  -3/target U V + (w.r-w.a)/(1+U) - (w.r-w.b)/(1-U) -
    w.r * odds V * slope U / correction U V

def dv (w : Weights) (U V : ℝ) :=
  4/target U V + (w.r-w.d)/(1+V) - (w.r-w.c)/(1-V) -
    w.r * odds U * slope V / correction U V

def loss (w : Weights) (X U V : ℝ) :=
  w.r * (slope X)^2 / correction U V / 2

lemma gaussian_eq {w : Weights} (hc : w.c + w.d = w.r)
    {u v : ℝ} (h : u^2 + v^2 < 1) :
    2 * log 2 * w.L (gaussian u v) = w.F u v := by
  have hu : u^2 < 1 := by nlinarith
  have hv : v^2 < 1 := by nlinarith
  obtain ⟨hu₁,hu₂⟩ := sides hu
  obtain ⟨hv₁,hv₂⟩ := sides hv
  have eq : 1-u^2-v^2 = (1+u)*(1-u)*((1+v)*(1-v))*correction u v := by
    rw [correction_eq hu hv]
    have h₁ := sub_pos.mpr hu
    have h₂ := sub_pos.mpr hv
    field_simp
    ring
  have h₂ : (0 : ℝ) < log 2 := log_pos (by norm_num)
  have h₄ : log 4 = 2 * log 2 := by
    rw [show (4 : ℝ) = 2*2 by norm_num, log_mul (by norm_num) (by norm_num)]
    ring
  simp only [L, gaussian, log₂, F]
  rw [log_div (target_pos h).ne' (by norm_num), h₄, eq,
    log_mul (mul_pos (mul_pos hu₁ hu₂) (mul_pos hv₁ hv₂)).ne' (correction_pos h).ne',
    log_mul (mul_pos hu₁ hu₂).ne' (mul_pos hv₁ hv₂).ne',
    log_mul hu₁.ne' hu₂.ne', log_mul hv₁.ne' hv₂.ne',
    show 2-2*v = 2*(1-v) by ring, show 2+2*v = 2*(1+v) by ring,
    log_mul (by norm_num : (2 : ℝ) ≠ 0) hv₂.ne', log_mul (by norm_num : (2 : ℝ) ≠ 0) hv₁.ne']
  unfold target
  rw [← hc]
  field_simp
  ring

lemma target_tangent {u v U V : ℝ} (h : u^2 + v^2 < 1) (H : U^2 + V^2 < 1) :
    log (target u v / 4) ≤ log (target U V / 4) +
      (-3/target U V)*(u-U) + (4/target U V)*(v-V) := by
  have h₁ := target_pos h
  have h₂ := target_pos H
  refine (tangent (div_pos h₁ (by norm_num : (0:ℝ) < 4))
    (div_pos h₂ (by norm_num : (0:ℝ) < 4))).trans (le_of_eq ?_)
  rw [add_assoc]
  congr 1
  field_simp
  unfold target
  ring

set_option maxHeartbeats 800000 in
lemma F_tangent {w : Weights} {u v U V k : ℝ} (h : u^2+v^2 < 1) (H : U^2+V^2 < 1)
    (hr : 0 ≤ w.r) (hk : 0 ≤ k) (ha : k ≤ w.r-w.a) (hb : k ≤ w.r-w.b)
    (hc : k ≤ w.r-w.c) (hd : k ≤ w.r-w.d) :
    w.F u v ≤ w.F U V +
      (w.du U V * (u-U) - (k - w.loss U U V)*(u-U)^2) +
      (w.dv U V * (v-V) - (k - w.loss V U V)*(v-V)^2) := by
  have h₁ := target_tangent h H
  have h₂ := log_pair (x := u) (X := U) (by nlinarith) (by nlinarith) hk ha hb
  have h₃ := log_pair (x := v) (X := V) (by nlinarith) (by nlinarith) hk hd hc
  have h₄ := mul_le_mul_of_nonneg_left (log_correction h H) hr
  unfold F du dv loss
  simp only [div_eq_mul_inv] at h₁ h₂ h₃ h₄ ⊢
  linarith only [h₁,h₂,h₃,h₄]

lemma square_cost {x g k : ℝ} (hg : |g| ≤ 1/10^8) (hk : 1/10 ≤ k) :
    g*x - k*x^2 ≤ 1/10^15 := by
  have h := sq_le_sq.mpr (hg.trans (le_abs_self _))
  nlinarith only [h, sq_nonneg (x-5*g), mul_le_mul_of_nonneg_right hk (sq_nonneg x)]

lemma certified {w : Weights} {U V k K : ℝ} (H : U^2+V^2 < 1)
    (he : w.c+w.d = w.r) (hr : 0 ≤ w.r) (hk : 0 ≤ k)
    (ha : k ≤ w.r-w.a) (hb : k ≤ w.r-w.b) (hc : k ≤ w.r-w.c) (hd : k ≤ w.r-w.d)
    (hu : |w.du U V| ≤ 1/10^8) (hv : |w.dv U V| ≤ 1/10^8)
    (ku : 1/10 ≤ k - w.loss U U V) (kv : 1/10 ≤ k - w.loss V U V)
    (hF : w.F U V + 2 * log 2 * K < -(1/10^13))
    {u v : ℝ} (h : u^2+v^2 < 1) : w.L (gaussian u v) < -K := by
  have h₂ : (0 : ℝ) < log 2 := log_pos (by norm_num)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2 * log 2 by positivity)
  rw [gaussian_eq he h]
  linarith only [hF, F_tangent h H hr hk ha hb hc hd, square_cost (x := u-U) hu ku,
    square_cost (x := v-V) hv kv]

end Weights
end C3c.Classes
