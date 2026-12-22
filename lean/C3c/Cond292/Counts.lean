module

public import C3c.Cond292.Independent
public import C3c.Cond292.Selection
public import C3c.Cond292.KT

@[expose] public section

/-! Converting typical probabilities into cardinality bounds.
Use distinct joint observations as edges even if several atoms give the same pair. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Cond292.Law
variable {Ω A B : Type} [Fintype Ω] (μ : Law Ω)

def info (F : Ω → A) (i : Ω) := -log (μ.mass F (F i))

lemma iid_info (b : ℕ) (F : Ω → A) (x : Fin b → Ω) :
    (μ.iid b).info (fun y => F ∘ y) x = μ.fluct (μ.info F) b x + b * μ.H F := by
  rw [info, iid_mass, log_prod (fun i _ => (μ.mass_pos F _).ne')]
  rw [fluct, show μ.H F = μ.E (μ.info F) from rfl, sub_add_cancel]
  simp only [info, sum_neg_distrib]

lemma mass_of_equiv (F : Ω → A) (G : Ω → B)
    (h : ∀ i j, F i = F j ↔ G i = G j) (i : Ω) :
    μ.mass F (F i) = μ.mass G (G i) := by
  unfold mass
  congr 1
  ext j
  simp [h j i]

lemma typical_bounds {J : Type} [Fintype J] (f : J → Ω → ℝ) (b : ℕ) (ε : ℝ)
    (F : Ω → A) (G : (Fin b → Ω) → B)
    (hg : ∀ x y, G x = G y ↔ F ∘ x = F ∘ y)
    (j : J) (hj : f j = μ.info F)
    (x : Fin b → Ω) (hx : x ∈ μ.typical f b ε) :
    exp (-(b:ℝ)*(μ.H F+ε)) ≤ (μ.iid b).mass G (G x) ∧
      (μ.iid b).mass G (G x) ≤ exp (-(b:ℝ)*(μ.H F-ε)) := by
  have hi := (mem_filter.mp hx).2 j
  rw [hj, abs_le] at hi
  have he := μ.iid_info b F x
  rw [info, ← (μ.iid b).mass_of_equiv G (fun y => F ∘ y) hg x] at he
  have hp := (μ.iid b).mass_pos G x
  exact ⟨(le_log_iff_exp_le hp).mp (by linarith), (log_le_iff_le_exp hp).mp (by linarith)⟩

lemma mass_sum [DecidableEq A] (F : Ω → A) (s : Finset A) :
    ∑ a ∈ s, μ.mass F a = ∑ i ∈ univ.filter (fun i => F i ∈ s), μ.w i := by
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun i => F i ∈ s) (g := F)
    (t := s) (fun i hi => (mem_filter.mp hi).2) μ.w]
  refine sum_congr rfl fun a ha => ?_
  unfold mass
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun hi => ⟨hi.symm ▸ ha, hi⟩, fun h => h.2⟩

lemma edge_lower [DecidableEq A] (F : Ω → A) (s : Finset Ω) (x : ℝ)
    (hs : 1/2 ≤ ∑ i ∈ s, μ.w i)
    (hu : ∀ i ∈ s, μ.mass F (F i) ≤ exp (-x)) :
    exp x / 2 ≤ (s.image F).card := by
  have h : 1/2 ≤ (s.image F).card * exp (-x) := by
    calc
      _ ≤ ∑ i ∈ s, μ.w i := hs
      _ ≤ ∑ a ∈ s.image F, μ.mass F a := by
        rw [mass_sum]
        exact sum_le_sum_of_subset_of_nonneg (fun i hi =>
          mem_filter.mpr ⟨mem_univ _, mem_image_of_mem _ hi⟩) (fun i _ _ => (μ.pos i).le)
      _ ≤ ∑ _ ∈ s.image F, exp (-x) := sum_le_sum fun _ ha => by
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        exact hu i hi
      _ = _ := by rw [sum_const,nsmul_eq_mul]
  rw [exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _)] at h
  linarith

lemma edge_upper (F : Ω → A) (s : Finset A) (x : ℝ)
    (hl : ∀ a ∈ s, exp (-x) ≤ μ.mass F a) :
    (s.card:ℝ) ≤ exp x := by
  have h : s.card * exp (-x) ≤ 1 := by
    have h₁ := sum_le_sum hl
    rw [sum_const, nsmul_eq_mul, mass_sum] at h₁
    exact h₁.trans ((sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun i _ _ => (μ.pos i).le)).trans μ.total.le)
  rwa [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), one_mul] at h

lemma projection_upper [DecidableEq A] [DecidableEq B] (F : Ω → A) (G : Ω → B) (s : Finset Ω)
    (U : s.image F → B) (x : ℝ)
    (hg : ∀ i (a : s.image F), F i = a.val → G i = U a)
    (hl : ∀ i ∈ s, exp (-x) ≤ μ.mass G (G i)) :
    ((univ.image U).card:ℝ) ≤ exp x := by
  apply μ.edge_upper G
  intro b hb
  obtain ⟨a,_,rfl⟩ := mem_image.mp hb
  obtain ⟨i,hi,he⟩ := mem_image.mp a.property
  rw [← hg i a he]
  exact hl i hi

lemma fiber_upper [DecidableEq A] (F : Ω → A) (G : Ω → B) (s : Finset Ω)
    (U : s.image F → B) (x y : ℝ)
    (hg : ∀ i (a : s.image F), F i = a.val → G i = U a)
    (hl : ∀ i ∈ s, exp (-x) ≤ μ.mass F (F i))
    (hu : ∀ i ∈ s, μ.mass G (G i) ≤ exp (-y)) (a : s.image F) :
    ((Hash.fiber U a).card:ℝ) ≤ exp (x-y) := by
  let t := Hash.fiber U a
  have h : t.card * exp (-x) ≤ exp (-y) := by
    calc
      _ = ∑ _ ∈ t.image Subtype.val, exp (-x) := by
        rw [sum_const, nsmul_eq_mul, card_image_of_injective _ Subtype.val_injective]
      _ ≤ ∑ z ∈ t.image Subtype.val, μ.mass F z := by
        refine sum_le_sum fun z hz => ?_
        obtain ⟨b,_,rfl⟩ := mem_image.mp hz
        obtain ⟨i,hi,he⟩ := mem_image.mp b.property
        rw [← he]
        exact hl i hi
      _ ≤ μ.mass G (U a) := by
        rw [mass_sum]
        apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => (μ.pos i).le)
        intro i hi
        obtain ⟨b,hb,he⟩ := mem_image.mp (mem_filter.mp hi).2
        exact mem_filter.mpr ⟨mem_univ i, (hg i b he.symm).trans (mem_filter.mp hb).2⟩
      _ ≤ _ := by
        obtain ⟨i,hi,he⟩ := mem_image.mp a.property
        rw [← hg i a he]
        exact hu i hi
  rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at h
  rwa [show x-y = -y+x by ring, exp_add]

end Cond292.Law
