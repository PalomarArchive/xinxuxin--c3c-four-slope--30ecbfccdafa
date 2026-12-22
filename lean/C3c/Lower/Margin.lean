module

public import C3c.Lower.Upper
public import C3c.Lower.Dimensions

@[expose] public section
/-! Error budget for one sufficiently long block. The tests only require
upper bounds. The target and the joint only require lower bounds. -/
noncomputable section
namespace C3c.Lower.Mixed
open Noise

def k₀ : ℕ := 10^12
def slack : ℝ := 1/10^20
def rate : ℝ := c₁ + 1/10^16

theorem rate_bounds : c₁ < rate ∧ 1 < rate ∧ rate < 2 := by norm_num [rate,c₁]

theorem rate_margin :
    rate*(mixed.M+slack) < (2-rate)*(mixed.D-slack) + (rate-1)*(mixed.J-slack) := by
  unfold rate c₁ slack
  linarith [mixed_M,mixed_D,mixed_J]

theorem base_bound (F : Test) : base F + γ*(log₂ F.σ/2) ≤ mixed.M := by
  cases F <;> simp only [base,Test.σ,show ∀ x : ℝ, γ*(x/2) = γ/2*x by intros; ring]
  · exact le_max_of_le_left (le_max_left mixed.s mixed.t)
  · exact le_max_of_le_left (le_max_right mixed.s mixed.t)
  · exact le_max_of_le_right (le_max_left mixed.plus mixed.minus)
  · exact le_max_of_le_right (le_max_right mixed.plus mixed.minus)

theorem test_log (F : Test) : log₂ F.σ/2 ≤ 10 := by
  have h := base_bound F
  unfold γ at h
  cases F <;> simp only [base] at h <;>
    linarith [mixed_M,bounds_I,bounds_G,bounds_Hw,bounds_e₀,bounds_Q]

theorem target_log : -10 ≤ log₂ v/2 := by
  have h := mixed_D
  simp only [mixed,γ] at h
  unfold v
  linarith [bounds_e₀]

theorem joint_log : -10 ≤ log₂ d/2 := by
  have h := mixed_J
  simp only [mixed,γ] at h
  unfold d
  linarith [bounds_U₀]

theorem upper_budget {n L : ℕ} (hn : 10^30 ≤ (n:ℝ)) (hl : L = ⌈γ*n⌉₊)
    {z : ℝ} (hz : z ≤ 10) (b g : ℝ) :
    n*(b+δ) + L*(g+z+74/N k₀) ≤ n*(b+γ*z+slack)+L*g := by
  have h₁ : γ*n ≤ (L:ℝ) := hl ▸ Nat.le_ceil _
  have h₂ : (L:ℝ) < γ*n+1 := by
    rw [hl]
    exact Nat.ceil_lt_add_one (by unfold γ; positivity)
  have h₃ := mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr h₁)
  unfold δ slack N k₀
  unfold γ at h₁ h₂ h₃ ⊢
  linarith

theorem lower_budget {n L : ℕ} (hn : 10^30 ≤ (n:ℝ)) (hl : L = ⌈γ*n⌉₊)
    {z : ℝ} (hz : -10 ≤ z) (b g : ℝ) :
    n*(b+γ*z-slack)+L*g ≤ n*(b-δ) + L*(g+z-74/N k₀) := by
  linarith [upper_budget hn hl (by linarith : -z ≤ 10) (-b) (-g)]

end C3c.Lower.Mixed
