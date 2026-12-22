module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-! Rational log enclosures, using the Taylor remainder for twice artanh. -/

@[expose] public section

namespace C3c.Classes
open Real

lemma log_interval (z y lo hi : ℝ) (n : ℕ)
    (hy : |y| < 1) (hz : (1+y)/(1-y) = z)
    (hl : lo ≤ 2 * ((∑ i ∈ Finset.range n, y^(2*i+1) / (2*i+1)) -
      |y|^(2*n+1) / (1-y^2)))
    (hu : 2 * ((∑ i ∈ Finset.range n, y^(2*i+1) / (2*i+1)) +
      |y|^(2*n+1) / (1-y^2)) ≤ hi) :
    lo ≤ log z ∧ log z ≤ hi := by
  have h := abs_le.mp (sum_range_sub_log_div_le hy n)
  rw [hz] at h
  constructor <;> linarith

set_option maxHeartbeats 1500000 in
lemma log2_bounds : 0.69314718055994530 ≤ log 2 ∧ log 2 ≤ 0.69314718055994532 := by
  apply log_interval _ (1/3) _ _ 18 <;> norm_num [Finset.sum_range_succ]


set_option maxHeartbeats 1500000 in
lemma logThreeHalves :
    0.40546510810816437 ≤ log (3/2) ∧ log (3/2) ≤ 0.4054651081081644 := by
  apply log_interval _ (1/5) _ _ 14 <;> norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 1500000 in
lemma binTarget :
    0.33099000590378526 ≤ log (1392345877/1000000000) ∧ log (1392345877/1000000000) ≤ 0.33099000590378529 := by
  apply log_interval _ (392345877/2392345877) _ _ 12 <;> norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 1500000 in
lemma binMinusV :
    -0.15355438081552388 ≤ log (857654123/1000000000) ∧ log (857654123/1000000000) ≤ -0.15355438081552385 := by
  apply log_interval _ (-142345877/1857654123) _ _ 9 <;> norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 1500000 in
lemma binPlusV :
    0.13308393490524721 ≤ log (1142345877/1000000000) ∧ log (1142345877/1000000000) ≤ 0.13308393490524724 := by
  apply log_interval _ (142345877/2142345877) _ _ 8 <;> norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 1500000 in
lemma prodTarget :
    0.20100841070266655 ≤ log (244527011/200000000) ∧ log (244527011/200000000) ≤ 0.20100841070266658 := by
  apply log_interval _ (44527011/444527011) _ _ 10 <;> norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 1500000 in
lemma prodMinusV :
    0.02699721835991321 ≤ log (205472989/200000000) ∧ log (205472989/200000000) ≤ 0.02699721835991324 := by
  apply log_interval _ (5472989/405472989) _ _ 5 <;> norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 1500000 in
lemma prodPlusV :
    -0.02774633909565225 ≤ log (194527011/200000000) ∧ log (194527011/200000000) ≤ -0.02774633909565222 := by
  apply log_interval _ (-5472989/394527011) _ _ 5 <;> norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 1500000 in
lemma excTarget :
    0.33205800097065528 ≤ log (11150669519/8000000000) ∧ log (11150669519/8000000000) ≤ 0.33205800097065531 := by
  apply log_interval _ (3150669519/19150669519) _ _ 12 <;> norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 1500000 in
lemma excMinusV :
    0.06224669631845817 ≤ log (10642248527/10000000000) ∧ log (10642248527/10000000000) ≤ 0.0622466963184582 := by
  apply log_interval _ (642248527/20642248527) _ _ 6 <;> norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 1500000 in
lemma excPlusV :
    -0.06638005860732098 ≤ log (9357751473/10000000000) ∧ log (9357751473/10000000000) ≤ -0.06638005860732095 := by
  apply log_interval _ (-642248527/19357751473) _ _ 7 <;> norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 1500000 in
lemma excPlusU :
    -0.32491522305543654 ≤ log (7225886099/10000000000) ∧ log (7225886099/10000000000) ≤ -0.32491522305543651 := by
  apply log_interval _ (-2774113901/17225886099) _ _ 12 <;> norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 1500000 in
lemma excMinusU :
    0.24483567873312349 ≤ log (12774113901/10000000000) ∧ log (12774113901/10000000000) ≤ 0.24483567873312352 := by
  apply log_interval _ (2774113901/22774113901) _ _ 11 <;> norm_num [Finset.sum_range_succ]

set_option maxHeartbeats 1500000 in
lemma excCorrection :
    -0.00034538463133604 ≤ log (9189180889384489247000000000000000000000/9192355239392547177476061774520650025929) ∧ log (9189180889384489247000000000000000000000/9192355239392547177476061774520650025929) ≤ -0.00034538463133601 := by
  apply log_interval _ (-3174350008057930476061774520650025929/18381536128777036424476061774520650025929) _ _ 3 <;> norm_num [Finset.sum_range_succ]

end C3c.Classes
