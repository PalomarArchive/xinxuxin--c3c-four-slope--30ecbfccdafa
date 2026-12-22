module

public import C3c.Lower.Residue

@[expose] public section
/-! One finite block suffices. We take n=t³ so the two projection
overheads n^(2/3) are exactly t², including before rounding. -/
noncomputable section
namespace C3c.Lower.Mixed
open Proj Real

def η : ℝ := 1/10^24
def δ : ℝ := 1/10^22

theorem log5 : 1 ≤ log₂ 5 ∧ log₂ 5 ≤ 3 := by
  have h := log_pos (by norm_num : (1:ℝ)<2)
  unfold log₂
  rw [le_div_iff₀ h,div_le_iff₀ h,one_mul]
  refine ⟨log_le_log (by norm_num) (by norm_num),?_⟩
  have hh := log_le_log (by norm_num : (0:ℝ)<5) (by norm_num : (5:ℝ) ≤ 2^3)
  rw [log_pow] at hh
  exact_mod_cast hh

theorem exp_gap {a b t : ℝ} (ht : 10^30 ≤ t) (h : a+t^2/4 ≤ b) :
    exp a * (1/exp b) ≤ η/2 := by
  rw [← div_eq_mul_one_div, ← exp_sub]
  refine le_trans (exp_le_exp.mpr (by linarith : a-b ≤ -(t^2/4))) ?_
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  have ht' : (10:ℝ)^30 ≤ t^2 := by nlinarith
  unfold η
  linarith [add_one_le_exp (t^2/4)]

theorem ratio_bounds {n m l : ℕ} {t ε : ℝ} (ht : 10^30 ≤ t)
    (he' : (n:ℝ)*ε = t^2/8)
    (hm : (n:ℝ)*e₀/2 + t^2 ≤ m)
    (hl : (n:ℝ)*e₀/2 + t^2 ≤ l*log₂ 5) :
    exp (n*((I+G)*log 2+2*ε)) * (1/(5:ℝ)^l) ≤ η/2 ∧
    exp (n*(e₀*log 2+ε)) * (1/(2:ℝ)^m * (1/(5:ℝ)^l)) ≤ η/2 := by
  have h₂ : 1/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hp : 0 < log 2 := by linarith
  unfold log₂ at hl
  rw [← mul_div_assoc,le_div_iff₀ hp] at hl
  have h₃ := mul_le_mul_of_nonneg_right hm hp.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg t)
  have h₅ := mul_le_mul_of_nonneg_right correction_budget.le
    (by positivity : 0 ≤ (n:ℝ)*log 2)
  have e₅ : (5:ℝ)^l = exp (l*log 5) := by rw [exp_natCast_mul,exp_log (by norm_num)]
  have e₂ : (2:ℝ)^m = exp (m*log 2) := by rw [exp_natCast_mul,exp_log (by norm_num)]
  rw [e₅,e₂,one_div_mul_one_div,← exp_add]
  constructor <;> apply exp_gap ht <;> linarith [sq_nonneg t]

theorem choose_length :
    ∃ (n : ℕ) (t ε : ℝ), 10^30 ≤ t ∧ 0 < ε ∧
      (n:ℝ)*ε = t^2/8 ∧ variance ≤ η*n*ε^2 ∧
      10^30 ≤ (n:ℝ) ∧ 2*t^2 + 4 ≤ (n:ℝ)*δ := by
  obtain ⟨j,hj⟩ := exists_nat_gt (max (10^30:ℝ) (64*variance/η))
  obtain ⟨h,h'⟩ := max_lt_iff.mp hj
  have hp : (0:ℝ) < j := by linarith
  rw [div_lt_iff₀ (by norm_num [η] : 0 < η)] at h'
  refine ⟨j^3,j,1/(8*j),h.le,by positivity,?_,?_,?_,?_⟩
  · push_cast; field_simp
  · push_cast
    rw [show η*(j:ℝ)^3*(1/(8*j))^2 = j*η/64 by field_simp; norm_num]
    linarith
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_right h.le (sq_nonneg (j:ℝ))]
  · push_cast
    unfold δ
    nlinarith [mul_le_mul_of_nonneg_right h.le (sq_nonneg (j:ℝ))]

theorem round_dimensions (n : ℕ) (t : ℝ) (hn : 10^30 ≤ (n:ℝ))
    (ht : 2*t^2 + 4 ≤ (n:ℝ)*δ) :
    ∃ m l : ℕ, m ≤ n ∧ n+l ≤ ⌈γ*n⌉₊ ∧
      (n:ℝ)*e₀/2+t^2 ≤ m ∧ (n:ℝ)*e₀/2+t^2 ≤ l*log₂ 5 ∧
      (m:ℝ)+l*log₂ 5 ≤ n*(e₀+δ) := by
  let z := n*e₀/2+t^2
  have hn' := Nat.cast_nonneg (α := ℝ) n
  have hp := mul_le_mul_of_nonneg_left bounds_e₀.1 hn'
  have hq := mul_le_mul_of_nonneg_left bounds_e₀.2 hn'
  have hz : 0 ≤ z := by unfold z; linarith [sq_nonneg t]
  have hu : z + 3 ≤ (n:ℝ)/2 := by unfold z; unfold δ at ht; linarith
  have h5 : 0 < log₂ 5 := by linarith [log5]
  let m := ⌈z⌉₊
  let l := ⌈z/log₂ 5⌉₊
  have hm : (m:ℝ) < z+1 := Nat.ceil_lt_add_one hz
  have hl : (l:ℝ)*log₂ 5 < z+log₂ 5 := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hz h5.le)) h5
    rw [add_mul,div_mul_cancel₀ _ h5.ne',one_mul] at h
    exact h
  have hl' := mul_le_mul_of_nonneg_left log5.1 (Nat.cast_nonneg (α := ℝ) l)
  refine ⟨m,l,?_,?_,Nat.le_ceil _,(div_le_iff₀ h5).mp (Nat.le_ceil _),?_⟩
  · exact_mod_cast (show (m:ℝ) ≤ n by linarith)
  · have h : (n:ℝ)+l ≤ γ*n := by unfold γ; linarith [log5]
    exact_mod_cast h.trans (Nat.le_ceil _)
  · unfold z at hm hl
    linarith [log5]

structure Good {d m l : ℕ} (r : ℕ) (M : Mat d m l) : Prop where
  large : 10^30 ≤ (↑(d+m):ℝ)
  length : Fintype.card (Idx d m l r) = ⌈γ*↑(d+m)⌉₊
  cost : (m:ℝ)+l*log₂ 5 ≤ ↑(d+m)*(e₀+δ)
  target : ↑(d+m)*(1+e₀-δ) ≤ H (words (d+m)) (output r M)
  joint : ↑(d+m)*(1+U₀-δ) ≤ H (words (d+m)) (inputs r M)

theorem good_matrices : ∃ (d m l r : ℕ) (M : Mat d m l), Good r M := by
  obtain ⟨n,t,ε,ht,he,he',hv,hn,hs⟩ := choose_length
  obtain ⟨m,l,hm,hl,hm',hl',hc⟩ := round_dimensions n t hn hs
  obtain ⟨h₁,h₂⟩ := ratio_bounds ht he' hm' hl'
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le' hm
  subst n
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hl
  have hn' : 0 < d+m := by exact_mod_cast (show (0:ℝ) < ↑(d+m) by linarith)
  obtain ⟨M,hD,hJ⟩ := select_matrices (r := r) he (by norm_num [η] : 0 ≤ η) hn' hv h₁ h₂
  refine ⟨d,m,l,r,M,hn,?_,hc,?_,?_⟩
  · rw [hr]
    simp [Idx,add_assoc]
  · unfold η at hD
    unfold δ
    linarith
  · unfold η at hJ
    unfold δ
    linarith

end C3c.Lower.Mixed
