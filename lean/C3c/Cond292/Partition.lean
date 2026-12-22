module

public import C3c.Cond292.Envelope
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

@[expose] public section

/-! Lower estimates for finite truncations of a discrete Gaussian.
For the shifted one-dimensional sum, compare the two lattice points at
distance at most k+2 to the two continuous tails beyond k+2. -/
noncomputable section
open Finset Filter MeasureTheory Real
open scoped Classical
namespace Cond292

def bell (a x : ℝ) := exp (-(1/(2*a))*x^2)

lemma bell_tail (a : ℝ) (ha : 0 < a) :
    ∃ N : ℕ, partition a / 2 - 3 ≤ ∫ x in (2:ℝ)..((N:ℝ)+2), bell a x := by
  have hi : Integrable (bell a) volume := integrable_exp_neg_mul_sq (by positivity)
  have he : (∫ x in Set.Ioi (0:ℝ), bell a x) = partition a / 2 := by
    unfold bell partition
    rw [integral_gaussian_Ioi, show π / (1/(2*a)) = 2*π*a by field_simp]
  have ht : Tendsto (fun n : ℕ => (n:ℝ)+2) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 2))
      tendsto_natCast_atTop_atTop
  have h := intervalIntegral_tendsto_integral_Ioi 0 hi.integrableOn ht
  rw [he] at h
  obtain ⟨N,hN⟩ := (h.eventually (lt_mem_nhds (show partition a/2-1 < partition a/2 by linarith))).exists
  have hu : (∫ x in (0:ℝ)..2, bell a x) ≤ 2 := by
    have h₁ := intervalIntegral.integral_mono (μ := volume) (f := bell a)
      (g := fun _ => (1:ℝ)) (show (0:ℝ) ≤ 2 by norm_num)
      hi.intervalIntegrable intervalIntegrable_const (fun x => exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (by simp; positivity) (sq_nonneg x)))
    simpa using h₁
  refine ⟨N,?_⟩
  have heq := intervalIntegral.integral_add_adjacent_intervals (a := (0:ℝ)) (b := 2)
    (c := (N:ℝ)+2) hi.intervalIntegrable hi.intervalIntegrable
  linarith

def neighbor (c : ℝ) (z : Bool × ℕ) : ℤ :=
  ⌊c⌋ + if z.1 then (z.2:ℤ)+1 else -((z.2:ℤ)+1)

lemma neighbor_inj (c : ℝ) : Function.Injective (neighbor c) := by
  rintro ⟨i,m⟩ ⟨j,n⟩ h
  cases i <;> cases j <;> simp [neighbor] at h ⊢ <;> omega

lemma bell_cell (a c : ℝ) (ha : 0 < a) (z : Bool × ℕ) :
    (∫ x in ((z.2:ℝ)+2)..(((z.2+1:ℕ):ℝ)+2), bell a x) ≤
      bell a (neighbor c z - c) := by
  have hi : Integrable (bell a) volume := integrable_exp_neg_mul_sq (by positivity)
  have hn : |(neighbor c z:ℝ)-c| ≤ (z.2:ℝ)+2 := by
    have h₁ := Int.floor_le c
    have h₂ := Int.lt_floor_add_one c
    rw [abs_le]
    unfold neighbor
    split <;> push_cast <;> constructor <;> linarith [Nat.cast_nonneg (α := ℝ) z.2]
  have h := intervalIntegral.integral_mono_on (μ := volume) (f := bell a)
    (g := fun _ => bell a (neighbor c z - c))
    (show (z.2:ℝ)+2 ≤ ((z.2+1:ℕ):ℝ)+2 by push_cast; linarith)
    hi.intervalIntegrable intervalIntegrable_const (by
      intro x hx
      apply exp_le_exp.mpr
      apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr (by positivity))
      exact sq_le_sq.mpr ((hn.trans hx.1).trans (le_abs_self _)))
  rw [intervalIntegral.integral_const, smul_eq_mul] at h
  push_cast at h ⊢
  linarith

lemma bell_sum (a c : ℝ) (ha : 0 < a) :
    ∃ s : Finset ℤ, partition a - 6 ≤ ∑ i ∈ s, bell a (i-c) := by
  obtain ⟨N,hN⟩ := bell_tail a ha
  let t := (univ : Finset Bool) ×ˢ range N
  have hi : Integrable (bell a) volume := integrable_exp_neg_mul_sq (by positivity)
  have h := intervalIntegral.sum_integral_adjacent_intervals (n := N)
    (a := fun k => (k:ℝ)+2) (fun _ _ => hi.intervalIntegrable)
  refine ⟨t.image (neighbor c),?_⟩
  rw [sum_image (neighbor_inj c).injOn]
  apply le_trans _ (sum_le_sum (s := t) fun z _ => bell_cell a c ha z)
  unfold t
  rw [sum_product]
  simp only [h, Nat.cast_zero, zero_add, sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul,
    Nat.cast_ofNat]
  linarith

def gibbs (a b r : ℝ) (z : ℤ × ℤ) := bell a z.1 * bell b (z.2 - r*z.1)

lemma gibbs_pos (a b r : ℝ) (z : ℤ × ℤ) : 0 < gibbs a b r z :=
  mul_pos (exp_pos _) (exp_pos _)

lemma gibbs_sum (a b r : ℝ) (ha : 0 < a) (hb : 0 < b) (hw : 6 ≤ partition b) :
    ∃ s : Finset (ℤ × ℤ), ∀ t ⊇ s,
      (partition a - 6)*(partition b - 6) ≤ ∑ z ∈ t, gibbs a b r z := by
  obtain ⟨s,hs⟩ := bell_sum a 0 ha
  simp only [sub_zero] at hs
  choose f hf using fun i : ℤ => bell_sum b (r*i) hb
  let u := s.biUnion f
  refine ⟨s ×ˢ u, fun t ht => ?_⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg ht (fun z _ _ => (gibbs_pos a b r z).le))
  rw [sum_product]
  apply le_trans (mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hw))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  simp only [gibbs, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact (hf i).trans (sum_le_sum_of_subset_of_nonneg
    (fun j hj => mem_biUnion.mpr ⟨i,hi,hj⟩) (fun _ _ _ => (exp_pos _).le))

end Cond292
