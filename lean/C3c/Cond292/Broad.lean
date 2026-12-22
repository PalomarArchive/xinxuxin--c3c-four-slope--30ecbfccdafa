module

public import C3c.Cond292.Merge

@[expose] public section

/-! A broad-lift criterion for (A2). Only the joint entropy needs a
lower bound. An integer complement to the observed row allows regression
even on the sum and difference fibers. -/
noncomputable section
open Real Finset
namespace Cond292

def Cov.cross (C : Cov) (l w : Row) :=
  (l.1:ℝ)*w.1*C.a + (l.2:ℝ)*w.2*C.b + (l.1*w.2+l.2*w.1:ℝ)*C.c

lemma Cov.residual (C : Cov) (l w : Row) (h : 0 < C.quad l)
    (hw : ((l.1:ℝ)*w.2-l.2*w.1)^2 = 1) :
    let r := C.cross l w / C.quad l
    C.form (w.1 - r * l.1) (w.2 - r * l.2) = C.det / C.quad l := by
  have h₀ (r : ℝ) :
      C.form (w.1 - r * l.1) (w.2 - r * l.2) =
        C.quad w - 2*r*C.cross l w + r^2*C.quad l := by
    unfold Cov.form Cov.quad Cov.cross
    ring
  have h₁ : C.quad w * C.quad l - (C.cross l w)^2 = C.det := by
    calc
      _ = ((l.1:ℝ)*w.2-l.2*w.1)^2 * C.det := by
        unfold Cov.det Cov.quad Cov.cross
        ring
      _ = _ := by rw [hw, one_mul]
  dsimp only
  rw [h₀, ← h₁]
  field_simp
  ring

lemma Cov.log_penalty (C : Cov) (l : Row) (h : 0 < C.quad l) (hd : 0 < C.det) :
    C.g l + Law.normal (C.det / C.quad l + 1/12) - C.gJ ≤ C.quad l / (24*C.det) := by
  have h₀ : 0 < 2*π*exp 1 := by positivity
  have h₁ : 0 < 1 + C.quad l / (12*C.det) := by positivity
  have h₂ : C.det / C.quad l + 1/12 =
      (C.det / C.quad l)*(1+C.quad l / (12*C.det)) := by field_simp
  rw [Cov.g, Law.normal, Cov.gJ, h₂, log_mul h₀.ne' h.ne',
    log_mul h₀.ne' (mul_pos (div_pos hd h) h₁).ne', log_mul (div_pos hd h).ne' h₁.ne',
    log_div hd.ne' h.ne']
  rw [show C.quad l / (24*C.det) = 1/2*(C.quad l / (12*C.det)) by ring]
  linarith only [log_le_sub_one_of_pos h₁]

namespace Law
variable {Ω : Type} [Fintype Ω] {L : ℕ} (hL : 0 < L)
  (μ : Law Ω) (m : Moduli L) (S T : Ω → Vec L)

lemma split_quotient (l w : Row)
    (hinj : ∀ i j, readout S T l i = readout S T l j → readout S T w i = readout S T w j →
      (S i, T i) = (S j, T j)) :
    μ.quotientJ m S T ≤ μ.quotient m S T l +
      μ.cond (readout S T w) (fun i => (readout S T l i, (residue m (S i), residue m (T i)))) := by
  let U := readout S T l
  let W := readout S T w
  let R i := (residue m (S i), residue m (T i))
  have hc := μ.cond_le U R (residue m ∘ U) (by
    intro i j h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    simp only [U, Function.comp_apply, readout, Pi.add_apply, Pi.smul_apply, map_add, map_zsmul, h₁,h₂])
  have hh : μ.H (fun i => (S i, T i)) ≤ μ.H (fun i => (W i, (U i, R i))) := by
    apply μ.H_le
    intro i j h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    exact hinj i j (Prod.mk.inj h₂).1 h₁
  change μ.H (fun i => (S i,T i)) - μ.H R ≤ μ.cond U (residue m ∘ U) +
    μ.cond W (fun i => (U i,R i))
  unfold cond at hc ⊢
  linarith

include hL

lemma complement_bound (l w : Row)
    (hl : 1 ≤ (l.1:ℝ)^2 + (l.2:ℝ)^2)
    (hw : ((l.1:ℝ)*w.2-l.2*w.1)^2 = 1) :
    let C := μ.sigma m S T
    μ.cond (readout S T w) (fun i => (readout S T l i, (residue m (S i), residue m (T i)))) ≤
      L * normal (C.det / C.quad l + 1/12) := by
  let C := μ.sigma m S T
  let r := C.cross l w / C.quad l
  let a : ℝ := w.1 - r*l.1
  let b : ℝ := w.2 - r*l.2
  let c (j : Fin L) (i : Ω) := a * μ.E (scaled m S j) + b * μ.E (scaled m T j) +
    r * scaled m (readout S T l) j i
  have h : 0 < C.quad l := (μ.form_bound hL m S T _ _ hl).1
  have hd : 0 < C.det := μ.sigma_det hL m S T
  have he : C.form a b = C.det / C.quad l := C.residual l w h hw
  dsimp only
  apply μ.cond_gaussian m _ _ c (C.det / C.quad l + 1/12) (by positivity)
  · intro j i k hi
    simp only [c, scaled, (Prod.mk.inj hi).1]
  · intro i k hi
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Prod.mk.inj hi).2
    simp only [readout, Pi.add_apply, Pi.smul_apply, map_add, map_zsmul, h₁,h₂]
  · have eq : (∑ j, μ.E fun i => (scaled m (readout S T w) j i - c j i)^2) =
        μ.energy m S T a b := by
      refine sum_congr rfl fun j _ => ?_
      apply congrArg μ.E
      funext i
      congr 1
      simp [c, a, b, center, scaled, readout]
      ring
    rw [eq, ← he]
    have he' : μ.energy m S T a b + L*((a^2+b^2)/12) = L*C.form a b :=
      μ.energy_eq hL m S T a b
    linarith only [he', mul_nonneg (Nat.cast_nonneg (α := ℝ) L)
      (add_nonneg (sq_nonneg a) (sq_nonneg b))]

lemma gap_from_joint (l w : Row)
    (hl : 1 ≤ (l.1:ℝ)^2 + (l.2:ℝ)^2)
    (hw : ((l.1:ℝ)*w.2-l.2*w.1)^2 = 1)
    (hinj : ∀ i j, readout S T l i = readout S T l j → readout S T w i = readout S T w j →
      (S i, T i) = (S j, T j)) :
    let C := μ.sigma m S T
    μ.gap m S T l ≤ (L*C.gJ - μ.quotientJ m S T) + L*(C.quad l / (24*C.det)) := by
  let C := μ.sigma m S T
  have h : 0 < C.quad l := (μ.form_bound hL m S T _ _ hl).1
  have h₁ := C.log_penalty l h (μ.sigma_det hL m S T)
  have h₂ := μ.split_quotient m S T l w hinj
  have h₃ := μ.complement_bound hL m S T l w hl hw
  dsimp only [C] at h₁ h₃ ⊢
  unfold gap
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) L)]

/-- C11, finite criterion using only the joint entropy and the covariance. -/
theorem broad_A2
    (hj : L * (μ.sigma m S T).gJ - μ.quotientJ m S T ≤ 0.00001 * L)
    (hw : ∀ l ∈ ({sRow,tRow,pRow,qRow} : Finset Row),
      5000*(μ.sigma m S T).quad l ≤ (μ.sigma m S T).det) :
    μ.A2 m S T := by
  have aux (l w : Row) (hm : l ∈ ({sRow,tRow,pRow,qRow} : Finset Row))
      (hl : 1 ≤ (l.1:ℝ)^2+(l.2:ℝ)^2)
      (hd : ((l.1:ℝ)*w.2-l.2*w.1)^2 = 1)
      (hi : ∀ i j, readout S T l i = readout S T l j → readout S T w i = readout S T w j →
        (S i,T i) = (S j,T j)) : μ.gap m S T l ≤ 0.00002 * L := by
    have hp := μ.sigma_det hL m S T
    have hc : (μ.sigma m S T).quad l / (24*(μ.sigma m S T).det) ≤ 0.00001 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith only [hw l hm, hp]
    apply le_trans (μ.gap_from_joint hL m S T l w hl hd hi)
    linarith only [hj, mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) L)]
  apply μ.sufficient
  · apply aux sRow tRow (by simp) (by norm_num [sRow]) (by norm_num [sRow,tRow])
    simp [readout,sRow,tRow]
    exact fun _ _ hs ht => ⟨hs,ht⟩
  · apply aux tRow sRow (by simp) (by norm_num [tRow]) (by norm_num [tRow,sRow])
    simp [readout,sRow,tRow]
    exact fun _ _ ht hs => ⟨hs,ht⟩
  · apply aux pRow tRow (by simp) (by norm_num [pRow]) (by norm_num [pRow,tRow])
    intro i j h h'
    simp [readout,pRow,tRow] at h h'
    rw [h'] at h
    exact Prod.ext (add_right_cancel h) h'
  · apply aux qRow tRow (by simp) (by norm_num [qRow]) (by norm_num [qRow,tRow])
    intro i j h h'
    simp [readout,qRow,tRow] at h h'
    rw [h'] at h
    exact Prod.ext (add_right_cancel h) h'

end Law
end Cond292
