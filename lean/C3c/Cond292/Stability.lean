module

public import C3c.Cond292.Broad

@[expose] public section

/-! Stability of Gaussian comparison. The trace against a reference
precision matrix controls each row separately via an exact square. -/
noncomputable section
open Real
namespace Cond292

def Cov.traceAgainst (C R : Cov) :=
  (C.a*R.b + C.b*R.a - 2*C.c*R.c) / R.det

lemma Cov.trace_lower (C R : Cov) (l : Row) (hc : 0 < C.quad l)
    (hr : 0 < R.quad l) (hd : 0 < R.det) :
    C.quad l/R.quad l + C.det*R.quad l/(R.det*C.quad l) ≤ C.traceAgainst R := by
  unfold traceAgainst
  field_simp
  have h := sq_nonneg
    ((C.a*l.1 + C.c*l.2)*(R.c*l.1 + R.b*l.2) -
      (R.a*l.1 + R.c*l.2)*(C.c*l.1 + C.b*l.2))
  unfold quad det
  linarith only [h]

lemma log_stability {x t : ℝ} (hx : 0 < x) (ht : 0 < t) (ht' : t ≤ 1/4)
    (h : x-1-log x ≤ t^2) :
    1 - 2*t ≤ x ∧ x ≤ 1 + 3*t ∧ -3*t ≤ log x ∧ log x ≤ 3*t := by
  have h₁ := log_le_sub_one_of_pos (sqrt_pos_of_pos hx)
  rw [log_sqrt hx.le] at h₁
  have h₂ := sq_sqrt hx.le
  have h₃ : (√x-1)^2 ≤ t^2 := by nlinarith
  have h₄ := abs_le.mp (show |√x-1| ≤ t by simpa [abs_of_pos ht] using sq_le_sq.mp h₃)
  have h₅ : 1 - 2*t ≤ x := by nlinarith [sq_nonneg (√x-1)]
  have h₆ : x ≤ 1 + 3*t := by nlinarith [sq_nonneg t]
  exact ⟨h₅,h₆,by nlinarith,by linarith [log_le_sub_one_of_pos hx]⟩

namespace Law
variable {Ω : Type} [Fintype Ω] {L : ℕ} (μ : Law Ω) (m : Moduli L) (S T : Ω → Vec L)

/-- Lower entropy relative to an arbitrary positive definite reference R. -/
def Near (R : Cov) (t : ℝ) : Prop :=
  L*(R.gJ + ((μ.sigma m S T).traceAgainst R - 2)/2 - t^2/2) ≤ μ.quotientJ m S T

variable {R : Cov} {t : ℝ} (hL : 0 < L) (hd : 0 < R.det)
  (ht : 0 < t) (ht' : t ≤ 1/4) (h : μ.Near m S T R t)
include hL hd ht ht' h

lemma stable (l : Row) (hl : 1 ≤ (l.1:ℝ)^2 + (l.2:ℝ)^2) (hr : 0 < R.quad l) :
    let C := μ.sigma m S T
    |C.g l - R.g l| ≤ 1.5*t ∧
    C.quad l / C.det ≤ 2*(R.quad l / R.det) ∧
    L*(R.gJ - 3*t) ≤ μ.quotientJ m S T ∧
    L*C.gJ - μ.quotientJ m S T ≤ L * (t^2/2) := by
  let C := μ.sigma m S T
  have hl' : (0:ℝ) < L := by exact_mod_cast hL
  have hc : 0 < C.quad l := (μ.form_bound hL m S T _ _ hl).1
  have hcd : 0 < C.det := μ.sigma_det hL m S T
  let x := C.quad l / R.quad l
  let y := C.det*R.quad l/(R.det*C.quad l)
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < y := by unfold y; positivity
  have tr : x+y ≤ C.traceAgainst R := C.trace_lower R l hc hr hd
  have he : x*y = C.det/R.det := by unfold x y; field_simp
  have hv : C.gJ = R.gJ + (log x + log y)/2 := by
    rw [← log_mul hx.ne' hy.ne', he, log_div hcd.ne' hd.ne', Cov.gJ, Cov.gJ]
    ring
  have hj : L * C.gJ - μ.quotientJ m S T ≤
      L * ((log x + log y - C.traceAgainst R + 2 + t^2)/2) := by
    change L * (R.gJ + (C.traceAgainst R - 2)/2 - t^2/2) ≤ _ at h
    rw [hv]
    linarith only [h]
  have hj' : μ.quotientJ m S T ≤ L*C.gJ := μ.joint_bound hL m S T
  have hxy : x-1-log x + (y-1-log y) ≤ t^2 := by
    have h₁ := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr hj').trans hj) hl'
    linarith only [h₁,tr]
  have h₁ := log_le_sub_one_of_pos hx
  have h₂ := log_le_sub_one_of_pos hy
  obtain ⟨hx₁,_,hx₃,hx₄⟩ := log_stability hx ht ht' (by linarith only [hxy,h₂])
  obtain ⟨hy₁,_,_,_⟩ := log_stability hy ht ht' (by linarith only [hxy,h₁])
  refine ⟨?_,?_,?_,?_⟩
  · have hk : 2*π*exp 1 ≠ 0 := by positivity
    have hg : C.g l - R.g l = log x / 2 := by
      unfold Cov.g x
      rw [log_mul hk hc.ne', log_mul hk hr.ne', log_div hc.ne' hr.ne']
      ring
    rw [hg, abs_le]
    constructor <;> linarith only [hx₃,hx₄]
  · have hy' : 1/2 ≤ y := by linarith
    unfold y at hy'
    change C.quad l / C.det ≤ _
    field_simp at hy' ⊢
    linarith only [hy']
  · apply le_trans _ h
    apply mul_le_mul_of_nonneg_left _ hl'.le
    change R.gJ - 3*t ≤ R.gJ + (C.traceAgainst R - 2)/2 - t^2/2
    nlinarith only [hx₁,hy₁,tr,ht,ht']
  · exact hj.trans (mul_le_mul_of_nonneg_left (by linarith only [tr,h₁,h₂]) hl'.le)

lemma row_close (l w : Row) (hl : 1 ≤ (l.1:ℝ)^2+(l.2:ℝ)^2)
    (hw : ((l.1:ℝ)*w.2-l.2*w.1)^2 = 1)
    (hi : ∀ i j, readout S T l i = readout S T l j → readout S T w i = readout S T w j →
      (S i,T i) = (S j,T j))
    (hr : 0 < R.quad l) (hb : R.quad l / R.det ≤ t) :
    |μ.quotient m S T l - L*R.g l| ≤ L*(3*t) := by
  let C := μ.sigma m S T
  obtain ⟨h₁,h₂,_,h₄⟩ := μ.stable m S T hL hd ht ht' h l hl hr
  have he : C.quad l/(24*C.det) ≤ t/12 := by
    rw [show C.quad l/(24*C.det) = C.quad l/C.det/24 by ring]
    dsimp only [C]
    linarith only [h₂,hb]
  have hg := μ.gap_from_joint hL m S T l w hl hw hi
  dsimp only [gap] at hg
  have hl' := Nat.cast_nonneg (α := ℝ) L
  rw [abs_le] at h₁ ⊢
  constructor
  · have h₅ : t^2/2 ≤ t := by nlinarith
    dsimp only [C] at he
    linarith only [hg,h₄, mul_le_mul_of_nonneg_left he hl',
      mul_le_mul_of_nonneg_left h₁.1 hl', mul_le_mul_of_nonneg_left h₅ hl',mul_nonneg hl' ht.le]
  · linarith only [μ.quotient_bound hL m S T l hl, mul_le_mul_of_nonneg_left h₁.2 hl',
      mul_nonneg hl' ht.le]

end Law
end Cond292
