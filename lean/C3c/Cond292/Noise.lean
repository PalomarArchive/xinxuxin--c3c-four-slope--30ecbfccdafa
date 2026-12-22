module

public import C3c.Cond292.Reference
public import C3c.Cond292.Product

@[expose] public section

/-! A joint entropy certificate for the four deficits of a noisy lift.
Here a is the reference variance of S, b the residual variance of T,
and r the regression coefficient of T on S. -/
noncomputable section
open Finset Real
namespace Cond292.Law

variable {Ω : Type} [Fintype Ω] {L : ℕ}
  (μ : Law Ω) (m : Moduli L) (S T : Ω → Vec L)

/-- The two reference coordinates can be compared pointwise with the observations. -/
structure Noise (a b r : ℝ) where
  x : Fin L → Ω → ℝ
  y : Fin L → Ω → ℝ
  first : ∀ j i, |scaled m S j i - x j i| ≤ 2
  second : ∀ j i, |-r*scaled m S j i + scaled m T j i - y j i| ≤ 2
  entropy :
    L*(log (partition a-6) + log (partition b-6)) +
    (∑ j, μ.E fun i => x j i ^ 2)/(2*a) + (∑ j, μ.E fun i => y j i ^ 2)/(2*b)
      ≤ μ.quotientJ m S T

variable {a b r : ℝ} (hL : 0 < L) (ha : Wide a) (hb : Wide b) (hr : |r| ≤ 1)
  (Z : μ.Noise m S T a b r)
include hL ha hb Z

lemma gap_noise (l w : Row) (hl : 1 ≤ (l.1:ℝ)^2+(l.2:ℝ)^2)
    (hw : ((l.1:ℝ)*w.2-l.2*w.1)^2 = 1)
    (hi : ∀ i j, readout S T l i = readout S T l j → readout S T w i = readout S T w j →
      (S i,T i) = (S j,T j))
    (hx : (1^2+0^2)/12 + (l.2:ℝ)^2/12 ≤ 1)
    (hy : ((-r)^2+1^2)/12 + ((l.1:ℝ)+r*l.2)^2/12 ≤ 1) :
    μ.gap m S T l ≤ 0.000006*L := by
  let C := μ.sigma m S T
  have h₁ := μ.energy_lift m S T hL 1 0 _ Z.x (by simpa using Z.first) hx
  have h₂ := μ.energy_lift m S T hL (-r) 1 _ Z.y (by simpa using Z.second) hy
  have heq : C.form 1 0 = C.a := by simp [Cov.form]
  rw [heq] at h₁
  have h₃ : 0 < C.a := μ.sigma_a hL m S T
  have h₄ : 0 < C.form (-r) 1 :=
    (μ.form_bound hL m S T _ _ (by nlinarith [sq_nonneg r])).1
  have h₅ := reference_bound ha (by positivity) (Nat.cast_nonneg (α := ℝ) L) h₁
  have h₆ := reference_bound hb (by positivity) (Nat.cast_nonneg (α := ℝ) L) h₂
  have hg := C.envelope l r h₃ (μ.sigma_det hL m S T) (μ.form_bound hL m S T _ _ hl).1
  have hq := μ.split_quotient m S T l w hi
  have hc := μ.complement_bound hL m S T l w hl hw
  dsimp only [C] at hg h₅ h₆ hc
  unfold gap
  linarith only [h₅, h₆, mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg (α := ℝ) L),
    hq, hc, Z.entropy]

include hr in
theorem noise_A2 : μ.A2 m S T := by
  have h (l w : Row) (hl : 1 ≤ (l.1:ℝ)^2+(l.2:ℝ)^2)
      (hw : ((l.1:ℝ)*w.2-l.2*w.1)^2 = 1)
      (hi : ∀ i j, readout S T l i = readout S T l j → readout S T w i = readout S T w j →
        (S i,T i) = (S j,T j))
      (hx : (1^2+0^2)/12 + (l.2:ℝ)^2/12 ≤ 1)
      (hy : ((-r)^2+1^2)/12 + ((l.1:ℝ)+r*l.2)^2/12 ≤ 1) :
      μ.gap m S T l ≤ 0.00002*L :=
    (μ.gap_noise m S T hL ha hb Z l w hl hw hi hx hy).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
  have hr₂ : r^2 ≤ 1 := by nlinarith [sq_abs r, abs_nonneg r]
  obtain ⟨hr₁,hr₃⟩ := abs_le.mp hr
  apply μ.sufficient
  · apply h sRow tRow (by norm_num [sRow]) (by norm_num [sRow,tRow]) _ (by norm_num [sRow])
      (by norm_num [sRow]; nlinarith)
    simp [readout,sRow,tRow]
    exact fun _ _ hs ht => ⟨hs,ht⟩
  · apply h tRow sRow (by norm_num [tRow]) (by norm_num [tRow,sRow]) _ (by norm_num [tRow])
      (by norm_num [tRow]; nlinarith)
    simp [readout,sRow,tRow]
    exact fun _ _ ht hs => ⟨hs,ht⟩
  · apply h pRow tRow (by norm_num [pRow]) (by norm_num [pRow,tRow]) _ (by norm_num [pRow])
      (by norm_num [pRow]; nlinarith)
    intro i j h h'
    simp [readout,pRow,tRow] at h h'
    rw [h'] at h
    exact Prod.ext (add_right_cancel h) h'
  · apply h qRow tRow (by norm_num [qRow]) (by norm_num [qRow,tRow]) _ (by norm_num [qRow])
      (by norm_num [qRow]; nlinarith)
    intro i j h h'
    simp [readout,qRow,tRow] at h h'
    rw [h'] at h
    exact Prod.ext (add_right_cancel h) h'

end Cond292.Law
