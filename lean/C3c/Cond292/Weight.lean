module

public import C3c.Cond292.FlipLogs
public import C3c.Cond292.Defs

@[expose] public section

/-! Size of the uniform fixed-weight flip class, using the mode of a binomial. -/
noncomputable section
open Finset Real
namespace Cond292.Flip

def w : ℝ := 0.0066126356
def entropy := -(w*log w + (1-w)*log (1-w))
def term (n i : ℕ) := w^i * (1-w)^(n-i) * n.choose i

lemma positive : 0 < w ∧ w < 1 := by norm_num [w]

lemma recurrence {n i : ℕ} (hi : i < n) :
    term n (i+1) * ((i:ℝ)+1) * (1-w) = term n i * (n-i : ℝ) * w := by
  have h : (n.choose (i+1):ℝ) * ((i:ℝ)+1) = n.choose i * (n-i : ℝ) := by
    have hx := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq n i)
    simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hi.le] using hx
  have hp : (1-w)^(n-i) = (1-w)^(n-(i+1)) * (1-w) := by
    rw [← pow_succ, show n-(i+1)+1 = n-i by omega]
  unfold term
  rw [hp,pow_succ]
  linear_combination w^i * (1-w)^(n-(i+1)) * w * (1-w) * h

lemma term_pos {n i : ℕ} (hi : i ≤ n) : 0 < term n i := by
  have h := positive.1
  have h' := sub_pos.mpr positive.2
  have hc := Nat.choose_pos hi
  unfold term
  positivity

variable {n k : ℕ}

lemma peak (hk : k ≤ n) (he : (k:ℝ) = n*w) {i : ℕ} (hi : i ≤ n) :
    term n i ≤ term n k := by
  have hw := sub_pos.mpr positive.2
  rcases le_total i k with hik | hik
  · induction hik using Nat.decreasingInduction with
    | self => exact le_rfl
    | of_succ j hj ih =>
      refine le_trans ?_ (ih (by omega))
      have hj' : (j:ℝ)+1 ≤ k := by exact_mod_cast hj
      have hf : ((j:ℝ)+1)*(1-w) ≤ (n-j:ℝ)*w := by linarith only [hj',he,positive.1]
      apply le_of_mul_le_mul_right _ (show 0 < ((j:ℝ)+1)*(1-w) by positivity)
      rw [← mul_assoc (term n (j+1)),recurrence (hj.trans_le hk),mul_assoc]
      exact mul_le_mul_of_nonneg_left hf (term_pos (hj.le.trans hk)).le
  · induction i, hik using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih =>
      refine le_trans ?_ (ih (by omega))
      have hj' : (k:ℝ) ≤ j := by exact_mod_cast hj
      have hf : (n-j:ℝ)*w ≤ ((j:ℝ)+1)*(1-w) := by linarith only [hj',he,positive.2]
      apply le_of_mul_le_mul_right _ (show 0 < ((j:ℝ)+1)*(1-w) by positivity)
      rw [← mul_assoc (term n (j+1)),recurrence hi,mul_assoc]
      exact mul_le_mul_of_nonneg_left hf (term_pos (by omega)).le

lemma choose_bounds (hk : k ≤ n) (he : (k:ℝ) = n*w) :
    n*entropy - log (n+1:ℝ) ≤ log (n.choose k) ∧ log (n.choose k) ≤ n*entropy := by
  have hs : ∑ i ∈ range (n+1), term n i = 1 := by
    unfold term
    rw [← add_pow, add_sub_cancel, one_pow]
  have hu : term n k ≤ 1 := by
    rw [← hs]
    exact single_le_sum (fun i hi => (term_pos (Nat.le_of_lt_succ (mem_range.mp hi))).le)
      (mem_range.mpr (Nat.lt_succ_of_le hk))
  have hl := sum_le_card_nsmul (range (n+1)) (term n) (term n k)
    (fun i hi => peak hk he (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [hs,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at hl
  have h₁ := log_le_log zero_lt_one hl
  have h₂ := log_le_log (term_pos hk) hu
  rw [log_one, log_mul (by positivity) (term_pos hk).ne'] at h₁
  rw [log_one] at h₂
  have hw := positive.1
  have hw' := sub_pos.mpr positive.2
  have hc := Nat.choose_pos hk
  have h : log (term n k) = log (n.choose k) - n * entropy := by
    rw [term,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,Nat.cast_sub hk,he,entropy]
    ring
  constructor <;> linarith only [h,h₁,h₂]

end Cond292.Flip
