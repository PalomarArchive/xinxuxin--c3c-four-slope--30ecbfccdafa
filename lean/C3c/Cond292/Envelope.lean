module

public import C3c.Cond292.Broad

@[expose] public section

/-! A common reference Gaussian for the observation and its complement.
The two scalar logarithm bounds absorb the unit-cell correction without
a lower eigenvalue estimate for the actual discrete noise. -/
noncomputable section
open Real
namespace Cond292

def partition (a : ℝ) := √(2 * π * a)

lemma normal_partition (a : ℝ) (ha : 0 < a) :
    Law.normal a = log (partition a) + 1/2 := by
  rw [partition, log_sqrt (by positivity), Law.normal,
    show 2*π*exp 1*a = 2*π*a*exp 1 by ring, log_mul (by positivity) (by positivity), log_exp]
  ring

lemma normal_tangent {x a : ℝ} (hx : 0 < x) (ha : 0 < a) :
    Law.normal x ≤ log (partition a) + x/(2*a) := by
  have h := log_le_sub_one_of_pos (div_pos hx ha)
  rw [log_div hx.ne' ha.ne'] at h
  rw [normal_partition x hx, partition, partition, log_sqrt (by positivity),
    log_sqrt (by positivity), log_mul (by positivity) hx.ne', log_mul (by positivity) ha.ne',
    show x/(2*a) = (x/a)/2 by ring]
  linarith

lemma Cov.envelope (C : Cov) (l : Row) (r : ℝ) (ha : 0 < C.a) (hd : 0 < C.det)
    (hl : 0 < C.quad l) :
    C.g l + Law.normal (C.det/C.quad l + 1/12) ≤
      Law.normal (C.a + (l.2:ℝ)^2/12) +
      Law.normal (C.form (-r) 1 + ((l.1:ℝ)+r*l.2)^2/12) := by
  let x := C.a + (l.2:ℝ)^2/12
  let y := C.form (-r) 1 + ((l.1:ℝ)+r*l.2)^2/12
  have hx : 0 < x := by unfold x; positivity
  have hv : 0 < C.det/C.quad l + 1/12 := by positivity
  have he : C.quad l * (C.det/C.quad l + 1/12) ≤ x*y := by
    rw [mul_add, mul_div_cancel₀ _ hl.ne']
    have hid : x*y - (C.det + C.quad l*(1/12)) =
        (C.c - r*C.a - (l.2:ℝ)*((l.1:ℝ)+r*l.2)/12)^2 := by
      unfold x y Cov.form Cov.det Cov.quad
      ring
    linarith only [hid, sq_nonneg (C.c - r*C.a - (l.2:ℝ)*((l.1:ℝ)+r*l.2)/12)]
  have hy := pos_of_mul_pos_right ((mul_pos hl hv).trans_le he) hx.le
  have hg := log_le_log (mul_pos hl hv) he
  rw [log_mul hl.ne' hv.ne', log_mul hx.ne' hy.ne'] at hg
  change Law.normal (C.quad l) + _ ≤ Law.normal x + Law.normal y
  have hc : 2*π*exp 1 ≠ 0 := by positivity
  unfold Law.normal
  rw [log_mul hc hl.ne', log_mul hc hv.ne', log_mul hc hx.ne', log_mul hc hy.ne']
  linarith only [hg]

end Cond292
