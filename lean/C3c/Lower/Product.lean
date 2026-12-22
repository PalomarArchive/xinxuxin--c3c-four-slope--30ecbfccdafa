module

public import C3c.Lower.Binomial

@[expose] public section

/-! Independent products of finite laws. -/
noncomputable section
namespace C3c.Law
open Finset
open scoped Classical

variable {α β δ : Type*} (μ : Law α) (ν : Law β)

def prod : Law (α × β) where
  support := μ.support ×ˢ ν.support
  mass p := μ.mass p.1 * ν.mass p.2
  positive p hp := mul_pos (μ.positive _ (mem_product.mp hp).1) (ν.positive _ (mem_product.mp hp).2)
  outside p hp := by
    by_cases h : p.1 ∈ μ.support
    · rw [ν.outside _ (fun hh => hp (mem_product.mpr ⟨h,hh⟩)), mul_zero]
    · rw [μ.outside _ h, zero_mul]
  total := by
    rw [sum_product]
    simp only [← mul_sum, ν.total, mul_one, μ.total]

theorem avg_prod (f : α × β → ℝ) :
    (μ.prod ν).avg f = μ.avg (fun a => ν.avg (fun b => f (a,b))) := by
  simp only [avg, prod, sum_product, mul_sum, mul_assoc]

theorem avg_fst (f : α → ℝ) :
    (μ.prod ν).avg (fun p => f p.1) = μ.avg f := by simp [avg_prod, avg_const]

theorem avg_snd (f : β → ℝ) :
    (μ.prod ν).avg (fun p => f p.2) = ν.avg f := by simp [avg_prod, avg_const]

theorem avg_cross (f : α → ℝ) (g : β → ℝ) :
    (μ.prod ν).avg (fun p => f p.1 * g p.2) = μ.avg f * ν.avg g := by
  simp only [avg_prod, avg_mul]
  simp only [avg, sum_mul, mul_assoc]

theorem H_id : H μ id = entropy μ := by
  have hp : ∀ i ∈ μ.support, μ.prob id i = μ.mass i := by
    intro i hi
    simp [prob, sum_filter, hi]
  rw [H, image_id, entropy]
  congr 1
  exact sum_congr rfl fun i hi => by change μ.prob id i * log₂ (μ.prob id i) = _; rw [hp i hi]

theorem entropy_le_of_inj (f : α → δ) (hf : Function.Injective f) :
    entropy μ ≤ H μ f := by
  rw [← μ.H_id]
  exact μ.H_mono fun _ _ _ _ e => hf e

theorem avg_congr {f g : α → ℝ} (h : ∀ a ∈ μ.support, f a = g a) :
    μ.avg f = μ.avg g :=
  sum_congr rfl fun a ha => by rw [h a ha]

theorem entropy_prod : entropy (μ.prod ν) = entropy μ + entropy ν := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  apply mul_right_cancel₀ h₂.ne'
  rw [add_mul, Lower.entropy_avg, Lower.entropy_avg, Lower.entropy_avg, ← neg_add, ← μ.avg_fst ν,
    ← μ.avg_snd ν, ← avg_add]
  congr 1
  apply avg_congr
  intro p hp
  exact Real.log_mul (μ.positive _ (mem_product.mp hp).1).ne'
    (ν.positive _ (mem_product.mp hp).2).ne'

theorem avg_sq_add (f : α → ℝ) (g : β → ℝ) (hf : μ.avg f = 0) :
    (μ.prod ν).avg (fun p => (f p.1 + g p.2)^2) =
      μ.avg (fun a => f a ^ 2) + ν.avg (fun b => g b ^ 2) := by
  simp_rw [show ∀ x y : ℝ, (x+y)^2 = x^2 + 2*(x*y) + y^2 by intros; ring]
  rw [avg_add, avg_add, avg_mul, avg_cross, hf, zero_mul, mul_zero, add_zero,
    μ.avg_fst ν (fun a => f a ^ 2), μ.avg_snd ν (fun b => g b ^ 2)]

end C3c.Law
