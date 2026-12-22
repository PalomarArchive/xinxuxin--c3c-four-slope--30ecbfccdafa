module

public import C3c.Lower.Product

@[expose] public section

noncomputable section
namespace C3c.Law
open Finset
open scoped Classical

variable {α β δ : Type*} (μ : Law α)

theorem H_pair_le (f : α → β) (g : α → δ) :
    H μ (fun i => (f i,g i)) ≤ H μ f + H μ g := by
  let q := fun p : β × δ => μ.prob f p.1 * μ.prob g p.2
  have h := μ.code (fun i => (f i,g i)) q (by
    intro b hb
    simp only [mem_image] at hb; obtain ⟨i,hi,rfl⟩ := hb
    exact mul_pos (μ.prob_pos _ (mem_image_of_mem f hi)) (μ.prob_pos _ (mem_image_of_mem g hi)))
    (by
      refine le_trans (b := ∑ p ∈ μ.support.image f ×ˢ μ.support.image g, q p) ?_ ?_
      · apply sum_le_sum_of_subset_of_nonneg
        · intro p hp
          simp only [mem_image] at hp; obtain ⟨i,hi,rfl⟩ := hp
          exact mem_product.mpr ⟨mem_image_of_mem f hi,mem_image_of_mem g hi⟩
        · intro p hp _
          obtain ⟨hf,hg⟩ := mem_product.mp hp
          exact (mul_pos (μ.prob_pos _ hf) (μ.prob_pos _ hg)).le
      · rw [sum_product]
        simp only [q, ← mul_sum, μ.prob_total, mul_one, le_refl])
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  rw [add_mul, μ.H_log f, μ.H_log g, ← neg_add, ← avg_add]
  refine h.trans_eq ?_
  congr 1
  apply μ.avg_congr
  intro i hi
  exact Real.log_mul (μ.prob_pos _ (mem_image_of_mem f hi)).ne'
    (μ.prob_pos _ (mem_image_of_mem g hi)).ne'

theorem H_card_eq {f : α → β} (hf : Set.InjOn f ↑μ.support)
    (hu : ∀ i ∈ μ.support, μ.mass i = (μ.support.card:ℝ)⁻¹) :
    H μ f = log₂ μ.support.card := by
  have h (i) (hi : i ∈ μ.support) : μ.prob f (f i) = (μ.support.card:ℝ)⁻¹ := by
    have he : (μ.support.filter fun j => f j = f i) = {i} := by
      ext j
      rw [mem_filter, mem_singleton]
      exact ⟨fun h => hf h.1 hi h.2, by rintro rfl; exact ⟨hi,rfl⟩⟩
    rw [prob, he, sum_singleton, hu _ hi]
  rw [log₂, eq_div_iff (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne', μ.H_log,
    μ.avg_congr (g := fun _ => Real.log ((μ.support.card:ℝ)⁻¹))
      (fun i hi => by rw [h i hi]), avg_const, Real.log_inv, neg_neg]

theorem H_le_log {f : α → β} {s : Finset β} {n : ℕ} (hf : ∀ i ∈ μ.support, f i ∈ s)
    (hn : s.card ≤ n) : H μ f ≤ log₂ n := by
  have hs : μ.support.image f ⊆ s := image_subset_iff.mpr hf
  have hp := card_pos.mpr (μ.nonempty.image f)
  exact (μ.H_le_card f).trans (div_le_div_of_nonneg_right
    (Real.log_le_log (by exact_mod_cast hp) (by exact_mod_cast (card_le_card hs).trans hn))
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le)

end C3c.Law
