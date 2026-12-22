module

public import C3c.Cond292.LogBounds

@[expose] public section

/-! Rational log certificates for the fixed-weight flip parameters. -/
noncomputable section
open Real Finset
namespace Cond292.Flip
open Mixed

set_option maxHeartbeats 3000000

lemma log_flip :
    -50187729753917199745756/10^22 ≤ log (16531589/2500000000) ∧
    log (16531589/2500000000) ≤ -50187729753917199745755/10^22 := by
  have hlo := Real.sum_range_le_log_div (x := 3382982/13148607) (by norm_num) (by norm_num) 20
  have hhi := Real.log_div_le_sum_range_add (x := 3382982/13148607) (by norm_num) (by norm_num) 20
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 16531589/2500000000 by norm_num).symm
    (show (2:ℝ)^8 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma log_stay :
    -66345959388046243001/10^22 ≤ log (2483468411/2500000000) ∧
    log (2483468411/2500000000) ≤ -66345959388046243000/10^22 := by
  have hlo := Real.sum_range_le_log_div (x := 1233468411/3733468411) (by norm_num) (by norm_num) 25
  have hhi := Real.log_div_le_sum_range_add (x := 1233468411/3733468411) (by norm_num) (by norm_num) 25
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 2483468411/2500000000 by norm_num).symm
    (show (2:ℝ)^1 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma log_plus :
    6736411339679803389771/10^22 ≤ log (980682965381/500000000000) ∧
    log (980682965381/500000000000) ≤ 6736411339679803389772/10^22 := by
  have hlo := Real.sum_range_le_log_div (x := 480682965381/1480682965381) (by norm_num) (by norm_num) 25
  have hhi := Real.log_div_le_sum_range_add (x := 480682965381/1480682965381) (by norm_num) (by norm_num) 25
  norm_num [Finset.sum_range_succ] at hlo hhi
  norm_num
  constructor <;> linarith only [hlo, hhi]

lemma log_minus :
    7122800096884646393482/10^22 ≤ log (1019317034619/500000000000) ∧
    log (1019317034619/500000000000) ≤ 7122800096884646393483/10^22 := by
  have hlo := Real.sum_range_le_log_div (x := 19317034619/2019317034619) (by norm_num) (by norm_num) 6
  have hhi := Real.log_div_le_sum_range_add (x := 19317034619/2019317034619) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 1019317034619/1000000000000 by norm_num).symm
    (show (2:ℝ)^1 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma log_target :
    16247733489247745291326/10^22 ≤ log (1269317034619/250000000000) ∧
    log (1269317034619/250000000000) ≤ 16247733489247745291327/10^22 := by
  have hlo := Real.sum_range_le_log_div (x := 269317034619/2269317034619) (by norm_num) (by norm_num) 13
  have hhi := Real.log_div_le_sum_range_add (x := 269317034619/2269317034619) (by norm_num) (by norm_num) 13
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 1269317034619/1000000000000 by norm_num).symm
    (show (2:ℝ)^2 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

lemma log_joint :
    -3732174634456405091/10^22 ≤ log (999626852173528355524839/1000000000000000000000000) ∧
    log (999626852173528355524839/1000000000000000000000000) ≤ -3732174634456405090/10^22 := by
  have hlo := Real.sum_range_le_log_div (x := 499626852173528355524839/1499626852173528355524839) (by norm_num) (by norm_num) 25
  have hhi := Real.log_div_le_sum_range_add (x := 499626852173528355524839/1499626852173528355524839) (by norm_num) (by norm_num) 25
  norm_num [Finset.sum_range_succ] at hlo hhi
  have hs := log_mul (show (0:ℝ) ≠ 999626852173528355524839/1000000000000000000000000 by norm_num).symm
    (show (2:ℝ)^1 ≠ 0 by norm_num)
  rw [log_pow] at hs
  norm_num at hs
  norm_num
  constructor <;> linarith only [hlo, hhi, hs, two.1, two.2]

end Cond292.Flip
