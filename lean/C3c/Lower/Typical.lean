module

public import C3c.Lower.Independent

@[expose] public section

/-!
Weak typical sets for the finite counting argument. Controlling sums of
information contents directly allows arbitrary finite real laws. -/
noncomputable section
namespace C3c.Law
open Finset
open scoped Classical
variable {α β : Type*} (μ : Law α)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem avg_distinct (i j : ι) (hne : i ≠ j) (f g : α → ℝ) :
    (μ.iid ι).avg (fun p => f (p i) * g (p j)) = μ.avg f * μ.avg g := by
  let w := fun k a => (if k = i then f a else 1) * (if k = j then g a else 1)
  have h := μ.avg_independent w
  have he (k : ι) : μ.avg (w k) =
      (if k = i then μ.avg f else 1) * (if k = j then μ.avg g else 1) := by
    by_cases h₁ : k = i
    · simp [w,h₁,hne]
    by_cases h₂ : k = j
    · simp [w,h₂,Ne.symm hne]
    simp [w,h₁,h₂,avg_const]
  simp only [he, w, prod_mul_distrib, prod_ite_eq', mem_univ, ↓reduceIte] at h
  exact h

theorem iid_square (f : α → ℝ) (hf : μ.avg f = 0) :
    (μ.iid ι).avg (fun p => (∑ i, f (p i))^2) = Fintype.card ι * μ.avg (fun a => f a ^ 2) := by
  simp only [sq, sum_mul_sum]
  rw [avg_sum (μ.iid ι) (fun i p => ∑ j, f (p i) * f (p j))]
  have h (i : ι) : (μ.iid ι).avg (fun p => ∑ j, f (p i) * f (p j)) =
      μ.avg (fun a => f a * f a) := by
    rw [avg_sum (μ.iid ι) (fun j p => f (p i) * f (p j)), sum_eq_single i]
    · exact μ.avg_coord i (fun a => f a * f a)
    · intro j _ hne
      rw [μ.avg_distinct i j (Ne.symm hne), hf, zero_mul]
    · simp
  simp only [h, sum_const, card_univ, nsmul_eq_mul]

def centredInfo (f : α → β) (i : α) :=
  -Real.log (μ.prob f (f i)) - H μ f * Real.log 2

theorem info_mean (f : α → β) : μ.avg (μ.centredInfo f) = 0 := by
  unfold centredInfo
  simp_rw [← neg_one_mul (Real.log _)]
  rw [avg_sub, avg_mul, avg_const, H_log, neg_one_mul, sub_self]

theorem info_sum (f : α → β) (p : ι → α) (hp : p ∈ (μ.iid ι).support) :
    (∑ i, μ.centredInfo f (p i)) =
    -Real.log ((μ.iid ι).prob (fun q i => f (q i)) (fun i => f (p i))) -
      Fintype.card ι * (H μ f * Real.log 2) := by
  rw [μ.prob_iid, Real.log_prod (fun i _ =>
    (μ.prob_pos _ (mem_image_of_mem f (Fintype.mem_piFinset.mp hp i))).ne')]
  simp only [centredInfo, sum_sub_distrib, sum_neg_distrib, sum_const, card_univ, nsmul_eq_mul]

def weight (s : Finset α) := ∑ i ∈ s, μ.mass i

theorem weight_eq (s : Finset α) (hs : s ⊆ μ.support) :
    μ.weight s = μ.avg (fun i => if i ∈ s then 1 else 0) := by
  simp only [weight, avg, mul_ite, mul_one, mul_zero, ← sum_filter]
  congr 1
  ext i
  simp only [mem_filter]
  exact (and_iff_right_of_imp (fun h => hs h)).symm

theorem typical_mass {γ : Type*} [Fintype γ] (f : γ → α → ℝ) (hf : ∀ j, μ.avg (f j) = 0)
    (n : ℕ) (ε η : ℝ) (he : 0 < ε) (hn : 0 < n)
    (hv : (∑ j, μ.avg (fun a => (f j a)^2)) ≤ η*n*ε^2) :
    ∃ s ⊆ (μ.iid (Fin n)).support, 1-η ≤ (μ.iid (Fin n)).weight s ∧
      ∀ p ∈ s, ∀ j, |∑ i, f j (p i)| ≤ n*ε := by
  let _ : DecidableEq (Fin n → α) := fun _ _ => Classical.propDecidable _
  let P := μ.iid (Fin n)
  let d := fun j (p : Fin n → α) => ∑ i, f j (p i)
  let s := P.support.filter (fun p => ∀ j, |d j p| ≤ n*ε)
  have hs : s ⊆ P.support := filter_subset _ _
  refine ⟨s,hs,?_,fun _ hp => (mem_filter.mp hp).2⟩
  have ha : P.avg (fun p => (n*ε)^2 * (1 - if p ∈ s then 1 else 0)) ≤
      P.avg (fun p => ∑ j, (d j p)^2) := by
    apply P.avg_mono
    intro p hp
    by_cases h : p ∈ s
    · rw [ite_eq_left h, sub_self, mul_zero]
      exact sum_nonneg fun _ _ => sq_nonneg _
    · have hh : ¬∀ j, |d j p| ≤ n*ε := fun e => h (mem_filter.mpr ⟨hp,e⟩)
      obtain ⟨j,hj⟩ := not_forall.mp hh
      simp only [h, ↓reduceIte, sub_zero, mul_one]
      refine le_trans ?_ (single_le_sum (f := fun j => (d j p)^2)
        (fun _ _ => sq_nonneg _) (mem_univ j))
      simpa using pow_le_pow_left₀ (by positivity) (le_of_not_ge hj) 2
  rw [avg_mul, avg_sub, avg_const, ← weight_eq _ _ hs, avg_sum P (fun j p => d j p ^ 2)] at ha
  have hv' (j : γ) : P.avg (fun p => d j p ^ 2) =
      n * μ.avg (fun i => (f j i)^2) := by
    simpa [P,d] using μ.iid_square (ι := Fin n) (f j) (hf j)
  simp_rw [hv', ← mul_sum] at ha
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < (n*ε)^2)
  change (n*ε)^2 * (1-η) ≤ (n*ε)^2 * P.weight s
  linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (α := ℝ) n)]

theorem typical_weight {γ : Type*} [Fintype γ] (f : γ → α → ℝ) (hf : ∀ j, μ.avg (f j) = 0)
    (n : ℕ) (ε : ℝ) (he : 0 < ε) (hn : 0 < n)
    (hv : 2 * (∑ j, μ.avg (fun a => (f j a)^2)) ≤ n*ε^2) :
    ∃ s ⊆ (μ.iid (Fin n)).support, 1/2 ≤ (μ.iid (Fin n)).weight s ∧
      ∀ p ∈ s, ∀ j, |∑ i, f j (p i)| ≤ n*ε := by
  exact μ.typical_mass f hf n ε (1/2) he hn (by linarith) |>.imp fun s h =>
    ⟨h.1,by linarith [h.2.1],h.2.2⟩

def typical (f : α → β) (ε : ℝ) (p : ι → α) :=
  |∑ i, μ.centredInfo f (p i)| ≤ Fintype.card ι * ε

theorem typical_prob (f : α → β) {ε : ℝ} (p : ι → α) (hp : p ∈ (μ.iid ι).support)
    (ht : μ.typical f ε p) :
    let w := (μ.iid ι).prob (fun q i => f (q i)) (fun i => f (p i))
    Real.exp (-Fintype.card ι * (H μ f * Real.log 2 + ε)) ≤ w ∧
      w ≤ Real.exp (-Fintype.card ι * (H μ f * Real.log 2 - ε)) := by
  have h := (μ.iid ι).prob_pos (fun q i => f (q i)) (by simp only [mem_image]; exact ⟨p,hp,rfl⟩)
  unfold typical at ht
  rw [μ.info_sum f p hp, abs_le] at ht
  dsimp only
  rw [← Real.le_log_iff_exp_le h, ← Real.log_le_iff_le_exp h]
  constructor <;> linarith

theorem count_images (f : α → β) (s : Finset α) (hs : s ⊆ μ.support)
    {r : ℝ} (h : ∀ p ∈ s, Real.exp (-r) ≤ μ.prob f (f p)) :
    ((s.image f).card : ℝ) ≤ Real.exp r := by
  have hd : s.image f ⊆ μ.support.image f := image_mono f hs
  have hle : ∑ _ ∈ s.image f, Real.exp (-r) ≤ 1 := by
    rw [← μ.prob_total f]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hd
      (fun i hi _ => (μ.prob_pos f hi).le))
    apply sum_le_sum
    intro i hi
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact h _ ha
  rw [sum_const,nsmul_eq_mul,Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)] at hle
  exact hle

theorem count_fiber (f : α → β) (s : Finset α) (hs : s ⊆ μ.support)
    {r q : ℝ} (h : ∀ p ∈ s, Real.exp (-r) ≤ μ.mass p)
    (h' : ∀ p ∈ s, μ.prob f (f p) ≤ Real.exp (-q)) (b : β) :
    ((s.filter (fun i => f i = b)).card : ℝ) ≤ Real.exp (r-q) := by
  by_cases hb : b ∈ s.image f
  · obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
    have hle : ∑ i ∈ s with f i = f a, Real.exp (-r) ≤ Real.exp (-q) := by
      refine le_trans ?_ (h' a ha)
      refine le_trans (sum_le_sum (fun i hi => h i (mem_filter.mp hi).1)) ?_
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hs)
        (fun i hi _ => (μ.positive _ (mem_filter.mp hi).1).le)
    rw [sum_const,nsmul_eq_mul,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),
      ← Real.exp_add, neg_add_eq_sub] at hle
    exact hle
  · have he : s.filter (fun i => f i = b) = ∅ := by
      ext i
      simp only [mem_filter, notMem_empty, iff_false]
      exact fun hi => hb (mem_image.mpr ⟨i,hi⟩)
    rw [he,card_empty,Nat.cast_zero]
    exact (Real.exp_pos _).le

theorem count_lower (s : Finset α) (h : 1/2 ≤ μ.weight s)
    {r : ℝ} (hu : ∀ p ∈ s, μ.mass p ≤ Real.exp (-r)) :
    Real.exp r / 2 ≤ (s.card : ℝ) := by
  have hle := h.trans (sum_le_sum hu)
  rw [sum_const,nsmul_eq_mul,Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)] at hle
  linarith

end C3c.Law
