module

public import C3c.Classes.R3Defs

/-! Entropy on the positive support and the common one-letter estimate for
the exact type and independent versions of the construction. -/
@[expose] public section
noncomputable section
namespace C3c.Classes.R3
open C3c.Lower Mixed Proj Amp Finset
open scoped Classical

theorem entropy_bridge {α β : Type} (μ : C3c.Law α) (f : α → β) :
    (onSupport μ).H (fun a => f a.val) = H μ f := by
  have hm (b : β) : (onSupport μ).mass (fun a => f a.val) b = μ.prob f b := by
    unfold Law.mass C3c.Law.prob
    rw [sum_filter]
    exact sum_attach μ.support (fun a => if f a = b then μ.mass a else 0)
  unfold Law.H
  simp_rw [hm]
  rw [show H μ f = -μ.avg (fun a => C3c.log₂ (μ.prob f (f a))) by
    rw [μ.avg_image f (fun b => C3c.log₂ (μ.prob f b))]; rfl]
  unfold C3c.Law.avg
  rw [← sum_neg_distrib]
  simp only [mul_neg]
  exact sum_attach μ.support (fun a => -(μ.mass a * C3c.log₂ (μ.prob f (f a))))

variable {n : ℕ} {μ : C3c.Law (Word n)}

/-- Only the averaged one-letter distribution is needed. -/
structure Source (μ : C3c.Law (Word n)) : Prop where
  valid : ∀ p ∈ μ.support, Valid p
  mean : ∀ f : Sample → ℝ, μ.avg (fun p => ∑ i, f (p i)) = n * draw.avg f

private def flip (a : Sample) : Sample := ((1-bit a, atom a), a.2)

private theorem flip_avg {α : Type} (ν : C3c.Law α) (e : α → α)
    (he : ∀ a ∈ ν.support, e a ∈ ν.support)
    (hi : ∀ a, e (e a) = a) (hm : ∀ a ∈ ν.support, ν.mass (e a) = ν.mass a)
    (f : α → ℝ) : ν.avg (fun a => f (e a)) = ν.avg f := by
  refine sum_bij' (fun a _ => e a) (fun a _ => e a) he he
    (fun a _ => hi a) (fun a _ => hi a) ?_
  intro a ha
  dsimp
  rw [hm a ha]

theorem UniformType.source (h : UniformType μ) : Source μ := by
  have hf : ∀ a ∈ fairTable, flip a ∈ fairTable := by decide +kernel
  have hi (a) : flip (flip a) = a := by simp [flip, bit, atom]
  have hv (p) (hp : p ∈ μ.support) := ((h.1 p).mp hp).1
  have he (p) (hp : p ∈ μ.support) : read flip p ∈ μ.support := by
    exact (h.1 _).mpr ⟨fun i => hf _ (hv _ hp i), ((h.1 _).mp hp).2⟩
  refine ⟨hv, fun f => ?_⟩
  have hw := flip_avg μ (read flip) he (fun p => funext fun i => hi (p i))
    (fun p hp => (h.2 _ (he p hp)).trans (h.2 _ hp).symm) (fun p => ∑ i, f (p i))
  have hd := flip_avg draw flip (fun a ha => (mem_draw _).mpr (hf _ ((mem_draw _).mp ha)))
    hi (by
      intro a ha
      have ha' := (mem_draw _).mp ha
      simp only [draw, ha', hf a ha', ↓reduceIte]
      rfl) f
  let g := fun z : Atom × ℕ => f ((0,z.1),z.2) + f ((1,z.1),z.2)
  have hg (a) (ha : a ∈ fairTable) : f a + f (flip a) = g (atom a,a.2) := by
    rcases a with ⟨⟨b,a⟩,w⟩
    rcases (sample_checks _ ha).1 with hb|hb <;> change b = _ at hb <;>
      subst b <;> simp [g,flip,bit,atom,add_comm]
  have eq : μ.avg (fun p => ∑ i, g (atom (p i), (p i).2)) =
      n * draw.avg (fun a => g (atom a, a.2)) :=
    (μ.avg_congr (fun p hp => ((h.1 _).mp hp).2 g)).trans (μ.avg_const _)
  have hw' := μ.avg_congr (f := fun p => ∑ i, g (atom (p i), (p i).2))
    (g := fun p => (∑ i, f (p i)) + ∑ i, f (flip (p i))) (by
      intro p hp
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => (hg _ (hv _ hp i)).symm)
  unfold Amp.read at hw
  rw [hw', μ.avg_add, hw, draw.avg_congr (g := fun a => f a + f (flip a))
    (fun a ha => (hg _ ((mem_draw _).mp ha)).symm), draw.avg_add, hd] at eq
  linarith

theorem words_source (n : ℕ) : Source (words n) := by
  refine ⟨valid_word, fun f => ?_⟩
  rw [C3c.Law.avg_sum (words n) (fun (i : Fin n) p => f (p i))]
  simp only [words, draw.avg_coord _ f, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Code each coordinate with the one-letter probabilities. The total
expected code length depends only on the averaged letter law. -/
theorem Source.read_le (h : Source μ) {β : Type} (f : Sample → β) :
    H μ (read f) ≤ n * H draw f := by
  have hq (i : Fin n) :
      H μ (fun p => f (p i)) * Real.log 2 ≤
        -μ.avg (fun p => Real.log (draw.prob f (f (p i)))) := by
    have hs : μ.support.image (fun p => f (p i)) ⊆ draw.support.image f := by
      intro b hb
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
      exact mem_image_of_mem f ((mem_draw _).mpr (h.valid p hp i))
    exact μ.code _ (draw.prob f) (fun b hb => draw.prob_pos f (hs hb))
      ((sum_le_sum_of_subset_of_nonneg hs (fun b hb _ =>
        (draw.prob_pos f hb).le)).trans_eq (draw.prob_total f))
  refine (μ.H_le_coordinates (read f)).trans ?_
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  rw [sum_mul, mul_assoc, draw.H_log, mul_neg,
    ← h.mean (fun a => Real.log (draw.prob f (f a))),
    μ.avg_sum (fun (i : Fin n) p => Real.log (draw.prob f (f (p i)))),
    ← sum_neg_distrib]
  exact sum_le_sum fun i _ => hq i

end C3c.Classes.R3
