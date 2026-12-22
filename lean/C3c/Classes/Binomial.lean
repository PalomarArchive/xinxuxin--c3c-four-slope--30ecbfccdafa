module

public import C3c.Classes.FiniteNoise
public import C3c.Classes.Entropy
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Data.Nat.Choose.Sum

/-! Binomial noise. The middle mass is controlled by Wallis' product,
and successive mass ratios by the first term of the artanh series. -/

@[expose] public section

noncomputable section
namespace C3c.Classes.FiniteNoise
open Real Finset

def p (n i : ℕ) : ℝ := (n.choose i : ℝ) / 2^n

lemma p_pos {i n : ℕ} (hi : i ≤ n) : 0 < p n i :=
  div_pos (by exact_mod_cast Nat.choose_pos hi) (by positivity)

lemma choose_total (n : ℕ) : (∑ i ∈ range (n+1), (n.choose i : ℝ)) = 2^n := by
  exact_mod_cast Nat.sum_range_choose n

def binom (n : ℕ) : Law (Fin (n+1)) where
  p i := p n i
  pos i := p_pos (Nat.le_of_lt_succ i.isLt)
  total := by
    rw [Fin.sum_univ_eq_sum_range (p n) (n+1)]
    simp only [p,div_eq_mul_inv,← Finset.sum_mul,choose_total]
    exact mul_inv_cancel₀ (by positivity)

lemma second_moment (n : ℕ) :
    (∑ i ∈ range (n+1), (n.choose i : ℝ) * ((i:ℝ)-n/2)^2) = 2^n*(n:ℝ)/4 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_choose_succ_mul (fun i _ => ((i:ℝ)-(↑(n+1 : ℕ):ℝ)/2)^2) n, ← sum_add_distrib]
    trans ∑ i ∈ range (n+1), (2*((n.choose i : ℝ)*((i:ℝ)-n/2)^2) + (n.choose i : ℝ)* (1/2))
    · apply sum_congr rfl
      intro i _
      push_cast
      ring
    · rw [sum_add_distrib,← mul_sum,← Finset.sum_mul,ih,choose_total]
      push_cast
      ring

lemma variance (n : ℕ) :
    (∑ i, (binom n).p i * ((i.val:ℝ)-n/2)^2) = (n:ℝ)/4 := by
  simp only [binom]
  rw [Fin.sum_univ_eq_sum_range (fun i => p n i * ((i:ℝ)-n/2)^2) (n+1)]
  simp only [p, div_eq_mul_inv, mul_right_comm _ ((2^n:ℝ)⁻¹),
    ← Finset.sum_mul]
  have he := second_moment n
  simp only [div_eq_mul_inv] at he
  rw [he]
  field_simp

lemma wallis_mass (l : ℕ) :
    Wallis.W l * (2*(l:ℝ)+1) * p (2*l) l ^ 2 = 1 := by
  have he : ((2*l).choose l : ℝ) * (l.factorial : ℝ) * l.factorial =
      (2*l).factorial := by
    exact_mod_cast (show (2*l).choose l * l.factorial * l.factorial = (2*l).factorial by
      simpa [show 2*l-l=l by omega] using
        (Nat.choose_mul_factorial_mul_factorial (show l ≤ 2*l by omega)))
  have hp : 0 < ((2*l).choose l : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have hf : 0 < (l.factorial : ℝ) := by positivity
  rw [Wallis.W_eq_factorial_ratio, ← he]
  unfold p
  rw [show 4*l=(2*l)*2 by omega, pow_mul (2:ℝ) (2*l) 2]
  field_simp

lemma middle_log {l : ℕ} (hl : 0 < l) :
    log (π*l) + 2*log (p (2*l) l) ≤ 0 := by
  have hp := p_pos (show l ≤ 2*l by omega)
  have hw : π*l ≤ Wallis.W l * (2*(l:ℝ)+1) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Wallis.le_W l) (by positivity))
    field_simp
    nlinarith [pi_pos]
  have he := mul_le_mul_of_nonneg_right hw (sq_nonneg (p (2*l) l))
  rw [wallis_mass] at he
  have hlog := log_le_log (by positivity) he
  rw [log_mul (by positivity) (by positivity), log_pow, log_one] at hlog
  norm_num at hlog
  exact hlog

lemma ratio_log {x y : ℝ} (hy : 0 < y) (h : y ≤ x) :
    2 * ((x-y)/(x+y)) ≤ log x - log y := by
  have hx := hy.trans_le h
  have ht := sum_range_le_log_div (div_nonneg (sub_nonneg.mpr h) (by positivity))
    ((div_lt_iff₀ (show 0 < x+y by positivity)).mpr (by linarith)) 1
  have he : (1+(x-y)/(x+y))/(1-(x-y)/(x+y)) = x/y := by
    have hd : 0 < 1-(x-y)/(x+y) := by
      apply sub_pos.mpr
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    apply (div_eq_div_iff hd.ne' hy.ne').mpr
    field_simp
    ring
  rw [he,log_div hx.ne' hy.ne'] at ht
  norm_num at ht
  linarith

lemma tail_log (l k : ℕ) (hk : k ≤ l) :
    log (p (2*l) (l+k)) ≤ log (p (2*l) l) - (k:ℝ)^2/(l+1/2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h₁ : (k:ℝ) < l := by exact_mod_cast Nat.lt_of_succ_le hk
    have h₂ : 0 < (l:ℝ) - k := by linarith
    have hp := p_pos (show l+k ≤ 2*l by omega)
    have hr := Nat.choose_succ_right_eq (2*l) (l+k)
    have he : p (2*l) (l+(k+1)) =
        p (2*l) (l+k) * ((l:ℝ)-k) / (l+k+1) := by
      have hcast : ((2*l).choose (l+k+1) : ℝ) * (l+k+1) =
          ((2*l).choose (l+k) : ℝ) * ((l:ℝ)-k) := by
        rw [← Nat.cast_sub (by omega : k ≤ l)]
        exact_mod_cast (show (2*l).choose (l+k+1) * (l+k+1) =
          (2*l).choose (l+k) * (l-k) by rwa [show 2*l-(l+k)=l-k by omega] at hr)
      unfold p
      rw [← add_assoc]
      field_simp
      exact hcast
    have hh := ratio_log h₂ (show (l:ℝ)-k ≤ l+k+1 by linarith)
    have ha : 2 * (((l:ℝ)+k+1-(l-k))/(l+k+1+(l-k))) =
        ((k+1:ℝ)^2-k^2)/(l+1/2) := by
      have hd : 0 < (l:ℝ)+k+1+(l-k) := by linarith
      field_simp
      ring
    rw [ha,sub_div] at hh
    rw [he,log_div (by positivity) (by positivity),log_mul hp.ne' h₂.ne']
    push_cast
    linarith only [hh,ih (by omega)]


lemma pointwise_cost {l : ℕ} (hl : 0 < l) (i : Fin (2*l+1)) :
    log (π*l) / 2 + ((i.val:ℝ)-l)^2/(l+1/2) ≤ -log ((binom (2*l)).p i) := by
  have h : log (p (2*l) i.val) ≤ log (p (2*l) l) - ((i.val:ℝ)-l)^2/(l+1/2) := by
    rcases le_total l i.val with hi|hi
    · have h := tail_log l (i.val-l) (by omega)
      rwa [Nat.add_sub_of_le hi, Nat.cast_sub hi] at h
    · have h := tail_log l (l-i.val) (by omega)
      rw [show l+(l-i.val)=2*l-i.val by omega, Nat.cast_sub hi, sub_sq_comm] at h
      simpa only [p,Nat.choose_symm (by omega : i.val ≤ 2*l)] using h
  change _ ≤ -log (p (2*l) i.val)
  linarith only [middle_log hl,h]

lemma binom_H (n : ℕ) :
    (binom n).H id * log 2 = ∑ i, (binom n).p i * -log ((binom n).p i) := by
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  rw [Law.H, Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  have he : (binom n).mass id (id i) = (binom n).p i := by
    unfold Law.mass
    rw [sum_eq_single i]
    · simp
    · intro j _ h
      exact ite_eq_right h
    · simp
  rw [he]
  unfold log₂
  field_simp

lemma binomial_lower {l : ℕ} (hl : 0 < l) :
    G (2*l/4) - 1/(2*l) ≤ (binom (2*l)).H id := by
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hs := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (pointwise_cost hl i) ((binom (2*l)).pos i).le)
  rw [← binom_H] at hs
  have hv := variance (2*l)
  push_cast at hv
  rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hv
  simp only [mul_add, ← mul_assoc, sum_add_distrib, div_eq_mul_inv,
    ← Finset.sum_mul,Law.total,one_mul] at hs
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have he : G (2*l/4) * log 2 = (log (π*l) + 1)/2 := by
    unfold G log₂
    rw [show 2 * π * exp 1 * (2*l/4) = π*l*exp 1 by ring,
      log_mul (by positivity) (by positivity), log_exp]
    field_simp
  have ht : 1/2 - log 2 / (2*l) ≤ (2*l/4) / (l+1/2) := by
    field_simp
    nlinarith [log2_bounds.1]
  apply le_of_mul_le_mul_right _ h₂
  rw [sub_mul,he]
  rw [hv] at hs
  simp only [div_eq_mul_inv] at ht ⊢
  linarith only [hs, ht]

end C3c.Classes.FiniteNoise
