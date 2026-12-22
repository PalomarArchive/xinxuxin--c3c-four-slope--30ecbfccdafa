module

public import C3c.Lower.Entropy
public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Choose.Sum

@[expose] public section

/-! L-Binom. Wallis' finite product controls the central atom. Off centre,
a telescoping logarithmic estimate gives the quadratic lower bound on
information needed to recover the Gaussian entropy constant. -/

noncomputable section
namespace C3c.Lower
open Finset Real

def binom (n : ℕ) : Law ℕ where
  support := range (n+1)
  mass k := (n.choose k : ℝ) / 2^n
  positive := by
    intro k hk
    exact div_pos (by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hk)))
      (by positivity)
  outside := by
    intro k hk
    rw [Nat.choose_eq_zero_of_lt (by simp at hk; omega), Nat.cast_zero, zero_div]
  total := by
    rw [← sum_div, ← Nat.cast_sum, Nat.sum_range_choose]
    push_cast
    exact div_self (by positivity)

theorem binom_avg_succ (n : ℕ) (f : ℕ → ℝ) :
    (binom (n+1)).avg f = (binom n).avg (fun i => (f i + f (i+1))/2) := by
  simp only [Law.avg, binom, div_mul_eq_mul_div, ← sum_div]
  have h := Finset.sum_choose_succ_mul (fun i _ => f i) n
  rw [h, ← sum_add_distrib, pow_succ, ← div_div]
  simp only [← mul_add, ← mul_div_assoc, ← sum_div]
  ring

theorem binom_mean (n : ℕ) :
    (binom n).avg (fun i => (i:ℝ) - n/2) = 0 := by
  induction n with
  | zero => simp [Law.avg, binom]
  | succ n ih =>
    rw [binom_avg_succ, ← ih]
    congr 1
    funext i
    push_cast
    ring

theorem binom_var (n : ℕ) :
    (binom n).avg (fun i => ((i:ℝ) - n/2)^2) = n/4 := by
  induction n with
  | zero => simp [Law.avg, binom]
  | succ n ih =>
    rw [binom_avg_succ]
    calc
      _ = (binom n).avg (fun i => ((i:ℝ) - n/2)^2 + 1/4) := by
        congr 1
        funext i
        push_cast
        ring
      _ = _ := by rw [Law.avg_add, ih, Law.avg_const]; push_cast; ring

theorem binom_central (l : ℕ) :
    (binom (2*l)).mass l ^ 2 * (π*l) ≤ 1 := by
  have hc := Nat.choose_mul_factorial_mul_factorial (show l ≤ 2*l by omega)
  rw [show 2*l-l = l by omega] at hc
  have hc' := congrArg Nat.cast (α := ℕ) (β := ℝ) hc
  push_cast at hc'
  have hp : 0 < ((2*l).choose l : ℝ) := by
    exact_mod_cast Nat.choose_pos (show l ≤ 2*l by omega)
  have he : (binom (2*l)).mass l ^ 2 * (2*(l:ℝ)+1) * Wallis.W l = 1 := by
    rw [Wallis.W_eq_factorial_ratio]
    change ((↑((2*l).choose l) : ℝ) / 2^(2*l))^2 * _ * _ = _
    rw [← hc', show 4*l = 2*l*2 by omega, pow_mul (2:ℝ) (2*l) 2]
    field_simp
  have hl : π*l ≤ (2*(l:ℝ)+1)*Wallis.W l := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Wallis.le_W l) (by positivity))
    field_simp
    nlinarith [Real.pi_pos]
  rw [← he, mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (sq_nonneg _)

private theorem log_ratio {u v : ℝ} (hu : 0 < u) (h : u ≤ v) :
    (v-u)/((v+u)/2) ≤ log v - log u := by
  have hv := hu.trans_le h
  have ht : (v-u)/(v+u) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
  have h₀ := Real.sum_range_le_log_div (div_nonneg (sub_nonneg.mpr h) (by positivity)) ht 1
  rw [show (1+(v-u)/(v+u))/(1-(v-u)/(v+u)) = v/u by
    rw [div_eq_iff (by linarith : 1-(v-u)/(v+u) ≠ 0)]
    field_simp
    ring, Real.log_div hv.ne' hu.ne'] at h₀
  norm_num at h₀
  rw [div_div_eq_mul_div, mul_div_right_comm]
  linarith

private theorem mass_pos {n k : ℕ} (h : k ≤ n) : 0 < (binom n).mass k :=
  (binom n).positive k (mem_range.mpr (Nat.lt_succ_of_le h))

theorem binom_decay (l j : ℕ) (hj : j ≤ l) :
    log ((binom (2*l)).mass (l+j)) ≤ log ((binom (2*l)).mass l) -
      (j:ℝ)^2 / ((l:ℝ)+1/2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := Nat.choose_succ_right_eq (2*l) (l+j)
    have hm : (binom (2*l)).mass (l+(j+1)) * ((l:ℝ)+j+1) =
        (binom (2*l)).mass (l+j) * ((l:ℝ)-j) := by
      rw [show 2*l-(l+j) = l-j by omega] at h
      have hh := congrArg (fun x : ℕ => (x:ℝ)) h
      push_cast [Nat.cast_sub (by omega : j ≤ l)] at hh
      simp only [binom, div_mul_eq_mul_div, ← add_assoc]
      rw [hh]
    have hu : 0 < (l:ℝ)-j := sub_pos.mpr (by exact_mod_cast (show j < l by omega))
    have hs := congrArg Real.log hm
    rw [Real.log_mul (mass_pos (by omega)).ne' (by positivity),
      Real.log_mul (mass_pos (by omega)).ne' hu.ne'] at hs
    have ht := log_ratio (v := (l:ℝ)+j+1) hu (by linarith)
    rw [show ((l:ℝ)+j+1+(l-j))/2 = l+1/2 by ring] at ht
    push_cast
    specialize ih (by omega)
    simp only [div_eq_mul_inv] at ih ht ⊢
    linarith

theorem binom_information (l : ℕ) (hl : 0 < l) (k : ℕ) (hk : k ≤ 2*l) :
    log (π*l)/2 + ((k:ℝ)-l)^2 / ((l:ℝ)+1/2) ≤ -log ((binom (2*l)).mass k) := by
  have h₀ := mass_pos (show l ≤ 2*l by omega)
  have hc := Real.log_le_log (by positivity) (binom_central l)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_one,
    Nat.cast_ofNat] at hc
  by_cases hkl : l ≤ k
  · have h := binom_decay l (k-l) (by omega)
    rw [Nat.add_sub_of_le hkl, Nat.cast_sub hkl] at h
    linarith
  · have h := binom_decay l (l-k) (by omega)
    have he : (binom (2*l)).mass (l+(l-k)) = (binom (2*l)).mass k := by
      simp only [binom, Nat.choose_symm_of_eq_add (show 2*l = l+(l-k)+k by omega)]
    rw [he, Nat.cast_sub (by omega : k ≤ l), sub_sq_comm (l:ℝ) (k:ℝ)] at h
    linarith

theorem entropy_avg {α : Type*} (μ : Law α) :
    entropy μ * Real.log 2 = -μ.avg (fun a => Real.log (μ.mass a)) := by
  rw [entropy, Law.avg, neg_mul, sum_mul]
  congr 1
  apply sum_congr rfl
  intro a _
  rw [log₂, mul_assoc, div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

theorem binom_entropy (l : ℕ) (hl : 0 < l) :
    log₂ (π * exp 1 * l)/2 - 1/(2*(l:ℝ)) ≤ entropy (binom (2*l)) := by
  let μ := binom (2*l)
  have h := μ.avg_mono (f := fun i => log (π*l)/2 +
      (1/((l:ℝ)+1/2))*((i:ℝ)-(2*l:ℕ)/2)^2)
      (g := fun i => (-1)*log (μ.mass i)) (by
    intro i hi
    have hki : i ≤ 2*l := Nat.le_of_lt_succ (mem_range.mp hi)
    push_cast
    rw [mul_div_cancel_left₀ (l:ℝ) (by norm_num : (2:ℝ) ≠ 0), one_div, inv_mul_eq_div, neg_one_mul]
    exact binom_information l hl i hki)
  rw [μ.avg_add, μ.avg_const, μ.avg_mul, μ.avg_mul, neg_one_mul, ← entropy_avg] at h
  unfold μ at h
  rw [binom_var] at h
  push_cast at h
  have h₂ : 1/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  apply le_of_mul_le_mul_right _ (by linarith : 0 < log 2)
  refine le_trans ?_ h
  have hid : log (π * exp 1 * l) = log (π*l) + 1 := by
    rw [mul_right_comm, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  rw [log₂, hid, sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ (by linarith : log 2 ≠ 0)]
  have hl' : 0 < (l:ℝ) := by exact_mod_cast hl
  have hsmall : 1/2 - 1/(2*(l:ℝ))*(1/2) ≤ 1/((l:ℝ)+1/2)*(2*l/4) := by
    field_simp
    linarith
  linarith [mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ 1/(2*(l:ℝ)))]

end C3c.Lower
