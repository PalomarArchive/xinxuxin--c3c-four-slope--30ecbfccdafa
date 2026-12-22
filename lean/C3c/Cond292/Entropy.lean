module

public import C3c.Cond292.Defs

@[expose] public section

/-! Elementary finite entropy estimates from the log-sum inequality. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Cond292.Law
variable {Ω A B C D : Type} [Fintype Ω] (μ : Law Ω)

lemma mass_pos (f : Ω → A) (i : Ω) : 0 < μ.mass f (f i) :=
  sum_pos (fun j _ => μ.pos j) ⟨i, by simp⟩

lemma E_mono {f g : Ω → ℝ} (h : ∀ i, f i ≤ g i) : μ.E f ≤ μ.E g :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (μ.pos i).le

lemma E_const (a : ℝ) : μ.E (fun _ => a) = a := by
  rw [E, ← sum_mul, μ.total, one_mul]

lemma E_add (f g : Ω → ℝ) : μ.E (fun i => f i + g i) = μ.E f + μ.E g := by
  simp only [E, mul_add, sum_add_distrib]

lemma E_sub (f g : Ω → ℝ) : μ.E (fun i => f i - g i) = μ.E f - μ.E g := by
  simp only [E, mul_sub, sum_sub_distrib]

lemma E_mul (a : ℝ) (f : Ω → ℝ) : μ.E (fun i => a * f i) = a * μ.E f := by
  simp only [E, mul_sum, mul_left_comm a]

lemma H_le {f : Ω → A} {g : Ω → B}
    (h : ∀ i j, g i = g j → f i = f j) : μ.H f ≤ μ.H g := by
  apply μ.E_mono
  intro i
  apply neg_le_neg
  apply log_le_log (μ.mass_pos g i)
  apply sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => (μ.pos j).le)
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact h j i hj

lemma H_eq {f : Ω → A} {g : Ω → B}
    (h : ∀ i j, f i = f j ↔ g i = g j) : μ.H f = μ.H g :=
  le_antisymm (μ.H_le fun i j => (h i j).mpr) (μ.H_le fun i j => (h i j).mp)

lemma cond_map (f : Ω → A) (g : A → B) :
    μ.cond f (g ∘ f) = μ.H f - μ.H (g ∘ f) := by
  unfold cond
  congr 1
  exact μ.H_eq fun i j => by simp [Prod.mk.injEq]; exact fun h => congrArg g h

/-- A conditional Kraft inequality on each observed fiber suffices. -/
lemma code_bound (f : Ω → A) (g : Ω → B) (cost : Ω → ℝ)
    (K : Ω → A → ℝ)
    (hk : ∀ i j, g i = g j → K j (f i) = exp (-cost i))
    (hs : ∀ j, ∑ a ∈ (univ.filter fun i => g i = g j).image f, K j a ≤ 1) :
    μ.cond f g ≤ μ.E cost := by
  let : DecidableEq (A × B) := Classical.typeDecidableEq _
  let F := fun i => (f i, g i)
  let r := fun i => μ.mass g (g i) * exp (-cost i) / μ.mass F (F i)
  have hr : μ.E r ≤ 1 := by
    unfold E
    rw [← μ.total, ← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem g hi),
      ← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem g hi) μ.w]
    refine sum_le_sum ?_
    intro b hb
    obtain ⟨j, _, rfl⟩ := mem_image.mp hb
    let s := univ.filter fun i => g i = g j
    change ∑ i ∈ s, μ.w i * r i ≤ μ.mass g (g j)
    apply le_trans _ (mul_le_of_le_one_right (μ.mass_pos g j).le (hs j))
    rw [mul_sum, ← sum_fiberwise_of_maps_to (s := s) (fun i hi => mem_image_of_mem f hi)]
    refine sum_le_sum ?_
    intro a ha
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    have hxg := (mem_filter.mp hx).2
    have ht : s.filter (fun i => f i = f x) = univ.filter (fun i => F i = F x) := by
      ext i
      simp [s, F, hxg, and_comm]
    rw [ht]
    apply le_of_eq
    calc
      _ = ∑ i ∈ univ.filter (fun i => F i = F x),
          μ.w i * (μ.mass g (g j) * K j (f x) / μ.mass F (F x)) := by
        refine sum_congr rfl ?_
        intro i hi
        have he := (mem_filter.mp hi).2
        have hf : f i = f x := congrArg Prod.fst he
        have hg : g i = g j := (show g i = g x from congrArg Prod.snd he).trans hxg
        dsimp only [r]
        rw [he, hg, ← hk i j hg, hf]
      _ = _ := by
        rw [← sum_mul]
        change μ.mass F (F x) * (μ.mass g (g j) * K j (f x) / μ.mass F (F x)) = _
        exact mul_div_cancel₀ _ (μ.mass_pos F x).ne'
  have hh : μ.E (fun i => -log (μ.mass F (F i)) - -log (μ.mass g (g i)) - cost i)
      ≤ μ.E (fun i => r i - 1) := by
    apply μ.E_mono
    intro i
    have h := log_le_sub_one_of_pos (show 0 < r i from
      div_pos (mul_pos (μ.mass_pos g i) (exp_pos _)) (μ.mass_pos F i))
    dsimp only [r] at h ⊢
    rw [log_div (mul_pos (μ.mass_pos g i) (exp_pos _)).ne' (μ.mass_pos F i).ne',
      log_mul (μ.mass_pos g i).ne' (exp_pos _).ne', log_exp] at h
    linarith
  rw [E_sub, E_sub, E_sub, E_const] at hh
  change μ.H F - μ.H g ≤ _
  unfold H
  linarith

/-- Conditioning reduces entropy if the new observation determines the old. -/
lemma cond_le (f : Ω → A) (g : Ω → B) (q : Ω → C)
    (hg : ∀ i j, g i = g j → q i = q j) :
    μ.cond f g ≤ μ.cond f q := by
  let F i := (f i, q i)
  let K j a := μ.mass F (a, q j) / μ.mass q (q j)
  unfold cond
  unfold H
  rw [← E_sub μ (fun i => -log (μ.mass F (F i)))]
  apply μ.code_bound f g _ K
  · intro i j hij
    dsimp only [K]
    rw [← hg i j hij]
    change μ.mass F (F i) / μ.mass q (q i) = _
    rw [show -(-log (μ.mass F (F i)) - -log (μ.mass q (q i))) =
          log (μ.mass F (F i)) - log (μ.mass q (q i)) by ring,
        ← log_div (μ.mass_pos F i).ne' (μ.mass_pos q i).ne',
        exp_log (div_pos (μ.mass_pos F i) (μ.mass_pos q i))]
  · intro j
    let s := univ.filter fun i => g i = g j
    let t := univ.filter fun i => q i = q j
    have eq (a : A) : μ.mass F (a, q j) = ∑ i ∈ t.filter (fun i => f i = a), μ.w i := by
      unfold mass
      congr 1
      ext i
      simp [F, t, and_comm]
    simp only [K, eq, div_eq_mul_inv, ← sum_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ (μ.mass_pos q j), one_mul]
    have inc : s.image f ⊆ t.image f := image_mono f fun i hi => by
      simp only [s, t, mem_filter, mem_univ, true_and] at hi ⊢
      exact hg i j hi
    apply le_trans (sum_le_sum_of_subset_of_nonneg inc
      (fun _ _ _ => sum_nonneg fun i _ => (μ.pos i).le))
    exact (sum_fiberwise_of_maps_to (s := t) (fun i hi => mem_image_of_mem f hi) μ.w).le

lemma submod (V : Ω → D) (f : Ω → A) (g : Ω → B) (q : Ω → C)
    (hf : ∀ i j, f i = f j → q i = q j)
    (hg : ∀ i j, g i = g j → q i = q j)
    (hv : ∀ i j, f i = f j → g i = g j → V i = V j) :
    μ.H V + μ.H q ≤ μ.H f + μ.H g := by
  have h := μ.cond_le f g q hg
  unfold cond at h
  have h₁ : μ.H (fun i => (f i, q i)) ≤ μ.H f :=
    μ.H_le fun i j hij => Prod.ext hij (hf i j hij)
  have h₂ : μ.H V ≤ μ.H (fun i => (f i, g i)) :=
    μ.H_le fun i j hij => hv i j (congrArg Prod.fst hij) (congrArg Prod.snd hij)
  linarith

lemma joint_le (f : Ω → A) (g : Ω → B) :
    μ.H (fun i => (f i, g i)) ≤ μ.H f + μ.H g := by
  have hz : μ.H (fun _ => ()) = 0 := by simp [H, mass, μ.total, E]
  have h := μ.submod (fun i => (f i, g i)) f g (fun _ => ())
    (by simp) (by simp) (fun _ _ hf hg => Prod.ext hf hg)
  rwa [hz, add_zero] at h

/-- D1, regrouping by the positive-mass pushforward support. -/
lemma H_image (f : Ω → A) :
    μ.H f = -(∑ a ∈ univ.image f, μ.mass f a * log (μ.mass f a)) := by
  unfold H E
  rw [← sum_fiberwise_of_maps_to (fun i hi => mem_image_of_mem f hi), ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  unfold mass
  rw [sum_mul, ← sum_neg_distrib]
  refine sum_congr rfl fun i hi => ?_
  dsimp only
  rw [(mem_filter.mp hi).2, mul_neg]

end Cond292.Law
