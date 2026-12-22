module

public import C3c.Lower.Defs

@[expose] public section

/-! Finite expectations, pushforwards and conditional code length inequalities.
We write the code lengths in nats and the entropies in bits. -/

noncomputable section
namespace C3c.Law
open Finset
open scoped Classical
variable {α β δ : Type*} (μ : Law α)

def avg (f : α → ℝ) := ∑ a ∈ μ.support, μ.mass a * f a

def prob (f : α → β) (b : β) := ∑ a ∈ μ.support with f a = b, μ.mass a

theorem avg_add (f g : α → ℝ) :
    μ.avg (fun a => f a + g a) = μ.avg f + μ.avg g := by
  simp [avg, mul_add, sum_add_distrib]

theorem avg_sub (f g : α → ℝ) :
    μ.avg (fun a => f a - g a) = μ.avg f - μ.avg g := by
  simp [avg, mul_sub, sum_sub_distrib]

theorem avg_mul (c : ℝ) (f : α → ℝ) :
    μ.avg (fun a => c * f a) = c * μ.avg f := by
  simp [avg, mul_sum, mul_left_comm]

theorem avg_const (c : ℝ) : μ.avg (fun _ => c) = c := by
  rw [avg, ← sum_mul, μ.total, one_mul]

theorem avg_mono {f g : α → ℝ} (h : ∀ a ∈ μ.support, f a ≤ g a) : μ.avg f ≤ μ.avg g :=
  sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (h a ha) (μ.positive a ha).le

theorem prob_pos (f : α → β) {b : β} (hb : b ∈ μ.support.image f) :
    0 < μ.prob f b := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
  exact sum_pos (fun i hi => μ.positive i (mem_filter.mp hi).1) ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩

theorem prob_total (f : α → β) : ∑ b ∈ μ.support.image f, μ.prob f b = 1 := by
  unfold prob
  rw [sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi), μ.total]

theorem avg_image (f : α → β) (g : β → ℝ) :
    μ.avg (fun a => g (f a)) = ∑ b ∈ μ.support.image f, μ.prob f b * g b := by
  symm
  apply sum_image'
  intro a _
  rw [prob, sum_mul]
  exact sum_congr rfl fun i hi => by dsimp; rw [(mem_filter.mp hi).2]

theorem H_log (f : α → β) :
    H μ f * Real.log 2 = -μ.avg (fun a => Real.log (μ.prob f (f a))) := by
  rw [μ.avg_image f (fun b => Real.log (μ.prob f b)), H, neg_mul, sum_mul]
  congr 1
  apply sum_congr rfl
  intro b _
  dsimp [log₂, prob]
  rw [mul_assoc, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem H_mono {f : α → β} {g : α → δ}
    (h : ∀ a ∈ μ.support, ∀ b ∈ μ.support, f a = f b → g a = g b) : H μ g ≤ H μ f := by
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  rw [H_log, H_log, neg_le_neg_iff]
  refine μ.avg_mono fun a ha => Real.log_le_log (μ.prob_pos f (mem_image_of_mem f ha)) ?_
  apply sum_le_sum_of_subset_of_nonneg
  · intro b hb
    obtain ⟨hb,hba⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨hb,h b hb a ha hba⟩
  · exact fun i hi _ => (μ.positive i (mem_filter.mp hi).1).le

theorem code (f : α → β) (q : β → ℝ)
    (hp : ∀ b ∈ μ.support.image f, 0 < q b)
    (ht : ∑ b ∈ μ.support.image f, q b ≤ 1) :
    H μ f * Real.log 2 ≤ -μ.avg (fun a => Real.log (q (f a))) := by
  rw [H_log, neg_le_neg_iff, μ.avg_image f (fun b => Real.log (q b)),
    μ.avg_image f (fun b => Real.log (μ.prob f b))]
  apply sub_nonpos.mp
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ b ∈ μ.support.image f, (q b - μ.prob f b) := by
      refine sum_le_sum fun b hb => ?_
      have p := μ.prob_pos f hb
      have h := Real.log_le_sub_one_of_pos (div_pos (hp b hb) p)
      rw [Real.log_div (hp b hb).ne' p.ne'] at h
      rw [← mul_sub]
      refine (mul_le_mul_of_nonneg_left h p.le).trans_eq ?_
      rw [mul_sub, mul_div_cancel₀ _ p.ne', mul_one]
    _ ≤ 0 := by rw [sum_sub_distrib, prob_total]; linarith

theorem conditional_code (f : α → β) (g : β → δ) (L : β → ℝ)
    (ht : ∀ d ∈ μ.support.image (g ∘ f),
      ∑ b ∈ μ.support.image f with g b = d, Real.exp (-L b) ≤ 1) :
    H μ f * Real.log 2 ≤ H μ (g ∘ f) * Real.log 2 + μ.avg (fun a => L (f a)) := by
  let p := μ.prob (g ∘ f)
  have hm : ∀ b ∈ μ.support.image f, g b ∈ μ.support.image (g ∘ f) := by
    intro b hb
    rw [← image_image]
    exact mem_image_of_mem g hb
  have h := μ.code f (fun b => p (g b) * Real.exp (-L b))
    (fun b hb => mul_pos (μ.prob_pos _ (hm b hb)) (Real.exp_pos _)) (by
      rw [← sum_fiberwise_of_maps_to hm]
      refine le_trans (b := ∑ d ∈ μ.support.image (g ∘ f), p d) ?_ (μ.prob_total _).le
      refine sum_le_sum fun d hd => ?_
      calc
        _ = p d * ∑ b ∈ μ.support.image f with g b = d, Real.exp (-L b) := by
          rw [mul_sum]
          exact sum_congr rfl fun b hb => by rw [(mem_filter.mp hb).2]
        _ ≤ p d := mul_le_of_le_one_right (μ.prob_pos _ hd).le (ht d hd))
  rw [H_log (f := g ∘ f)]
  refine h.trans_eq ?_
  rw [show ∀ x y : ℝ, -x+y = -(x-y) from fun _ _ => by ring, ← avg_sub]
  unfold p
  congr 1
  apply le_antisymm <;> apply avg_mono <;> intro a ha <;>
    rw [Real.log_mul (μ.prob_pos _ (hm _ (mem_image_of_mem f ha))).ne' (Real.exp_pos _).ne',
      Real.log_exp, sub_eq_add_neg] <;> exact le_rfl


theorem nonempty : μ.support.Nonempty := by
  by_contra! h
  have := μ.total
  simp [h] at this

theorem H_le_card (f : α → β) : H μ f ≤ log₂ (μ.support.image f).card := by
  let n := (μ.support.image f).card
  have hn : 0 < (n : ℝ) := by exact_mod_cast card_pos.mpr (μ.nonempty.image f)
  have h := μ.code f (fun _ => (n : ℝ)⁻¹) (fun _ _ => by positivity)
    (by simp only [sum_const, nsmul_eq_mul]; exact (mul_inv_cancel₀ hn.ne').le)
  rw [avg_const, Real.log_inv, neg_neg] at h
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr h

theorem H_nonneg (f : α → β) : 0 ≤ H μ f := by
  apply nonneg_of_mul_nonneg_left _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  rw [H_log, neg_nonneg]
  refine le_trans (b := μ.avg (fun _ => 0)) (μ.avg_mono fun a ha => ?_) (μ.avg_const 0).le
  refine Real.log_nonpos (μ.prob_pos _ (mem_image_of_mem f ha)).le ?_
  rw [← μ.total]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i hi _ => (μ.positive i hi).le

theorem H_const (c : β) : H μ (fun _ => c) = 0 := by
  apply le_antisymm _ (μ.H_nonneg _)
  simpa [image_const, μ.nonempty, log₂] using μ.H_le_card (fun _ => c)

end C3c.Law
