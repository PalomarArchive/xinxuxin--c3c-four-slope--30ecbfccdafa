module

public import C3c.Lower.Defs

@[expose] public section

/-!
Integer certificates for binary logarithms. The kernel evaluates only natural
number powers, divisions and comparisons. We round each term of the artanh
series down at scale 10^28, enclosing the total rounding error by the number
of terms. Range reduction keeps the argument of artanh in [0, 1/3].
-/

namespace C3c.Lower.LogBounds

def term (a b i : ℕ) :=
  10^28 * a^(2*i+1) / (b^(2*i+1) * (2*i+1))

def approx (a b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => approx a b n + term a b n

private theorem div_bounds (u v : ℕ) (hv : 0 < v) :
    (↑(u / v) : ℝ) ≤ (u : ℝ) / v ∧ (u : ℝ) / v ≤ ↑(u / v) + 1 := by
  have hv' : 0 < (v : ℝ) := by exact_mod_cast hv
  rw [le_div_iff₀ hv', div_le_iff₀ hv']
  exact ⟨by exact_mod_cast Nat.div_mul_le_self u v,
    by exact_mod_cast ((Nat.div_lt_iff_lt_mul hv).mp (Nat.lt_succ_self (u / v))).le⟩

private theorem approx_bounds (a b n : ℕ) (hb : 0 < b) :
    (approx a b n : ℝ) ≤ 10^28 * ∑ i ∈ Finset.range n,
      ((a : ℝ) / b)^(2*i+1) / (2*i+1) ∧
    10^28 * (∑ i ∈ Finset.range n, ((a : ℝ) / b)^(2*i+1) / (2*i+1)) ≤
      (approx a b n : ℝ) + n := by
  induction n with
  | zero => simp [approx]
  | succ n ih =>
    have h := div_bounds (10^28 * a^(2*n+1)) (b^(2*n+1)*(2*n+1)) (by positivity)
    push_cast at h
    rw [Finset.sum_range_succ, mul_add, div_pow, div_div, ← mul_div_assoc, approx]
    push_cast
    unfold term
    constructor <;> linarith

def scaled (a b : ℕ) := approx (a-b) (a+b) 30

private theorem scaled_bounds (a b : ℕ) (hb : 0 < b) (h₁ : b ≤ a) (h₂ : a ≤ 2*b) :
    (scaled a b : ℝ) ≤ 10^28 * (1/2 * Real.log ((a : ℝ)/b)) ∧
    10^28 * (1/2 * Real.log ((a : ℝ)/b)) ≤ (scaled a b : ℝ) + 31 := by
  let x : ℝ := ↑(a-b) / ↑(a+b)
  have hb' : 0 < (b : ℝ) := by exact_mod_cast hb
  have h₂' : (a : ℝ) ≤ 2*b := by exact_mod_cast h₂
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1/3 := by
    unfold x
    rw [Nat.cast_sub h₁, Nat.cast_add, div_le_iff₀ (by positivity)]
    linarith
  have hx1 : x < 1 := by linarith
  have hid : (1 + x) / (1 - x) = (a : ℝ) / b := by
    rw [div_eq_iff (by linarith : 1 - x ≠ 0)]
    unfold x
    rw [Nat.cast_sub h₁, Nat.cast_add]
    field_simp
    ring
  have htail : 10^28 * (x^(2*30+1) / (1-x^2)) ≤ 1 := by
    have h := pow_le_pow_left₀ hx hx' 2
    rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < 1-x^2)]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx' (2*30+1)) (by positivity)).trans ?_
    norm_num
    linarith
  have hlo := Real.sum_range_le_log_div hx hx1 30
  have hhi := Real.log_div_le_sum_range_add hx hx1 30
  rw [hid] at hlo hhi
  have h := approx_bounds (a-b) (a+b) 30 (by omega)
  unfold scaled
  norm_num only [Nat.cast_ofNat] at h
  unfold x at *
  constructor <;> linarith

/-- Integer witnesses for the interval endpoints of log₂(a/b) where a ≥ b.
`k` is the integer part. The interval has width 2·10⁻²². -/
theorem bounds (a b k z : ℕ) (hb : 0 < b) (h₁ : b * 2^k ≤ a) (h₂ : a ≤ 2*(b * 2^k))
    (hl : z * (scaled 2 1 + 31) ≤ 10^22 * (scaled a (b * 2^k) + k * scaled 2 1))
    (hu : 10^22 * (scaled a (b * 2^k) + 31 + k * (scaled 2 1 + 31)) ≤ (z+2) * scaled 2 1) :
    (z : ℝ) / 10^22 ≤ log₂ ((a : ℝ)/b) ∧ log₂ ((a : ℝ)/b) ≤ (z+2 : ℝ) / 10^22 := by
  have h := scaled_bounds a (b * 2^k) (by positivity) h₁ h₂
  have htwo := scaled_bounds 2 1 (by decide) (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one, div_one] at htwo
  have ha : 0 < a := lt_of_lt_of_le (by positivity) h₁
  have hid : Real.log ((a : ℝ)/↑(b * 2^k)) =
      Real.log ((a : ℝ)/b) - k * Real.log 2 := by
    push_cast
    rw [← div_div, Real.log_div (by positivity) (by positivity), Real.log_pow]
  rw [hid] at h
  have ht := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hl' := Nat.cast_le (α := ℝ) |>.mpr hl
  have hu' := Nat.cast_le (α := ℝ) |>.mpr hu
  push_cast at hl' hu'
  unfold log₂
  rw [le_div_iff₀ ht, div_le_iff₀ ht]
  constructor
  · linarith only [hl', h.1, mul_le_mul_of_nonneg_left htwo.1 (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left htwo.2 (Nat.cast_nonneg (α := ℝ) z)]
  · linarith only [hu', h.2, mul_le_mul_of_nonneg_left htwo.2 (Nat.cast_nonneg (α := ℝ) k),
      mul_le_mul_of_nonneg_left htwo.1 (show (0 : ℝ) ≤ ↑z + 2 by positivity)]

end C3c.Lower.LogBounds

namespace C3c.Lower.LogBounds

theorem bounds_inv (a b k z : ℕ) (hb : 0 < b) (h₁ : b * 2^k ≤ a) (h₂ : a ≤ 2*(b * 2^k))
    (hl : z * (scaled 2 1 + 31) ≤ 10^22 * (scaled a (b * 2^k) + k * scaled 2 1))
    (hu : 10^22 * (scaled a (b * 2^k) + 31 + k * (scaled 2 1 + 31)) ≤ (z+2) * scaled 2 1) :
    -((z+2 : ℝ) / 10^22) ≤ log₂ ((b : ℝ)/a) ∧ log₂ ((b : ℝ)/a) ≤ -((z : ℝ) / 10^22) := by
  have h := bounds a b k z hb h₁ h₂ hl hu
  have hinv : log₂ ((b : ℝ)/a) = -log₂ ((a : ℝ)/b) := by
    unfold log₂
    rw [← inv_div (a : ℝ) (b : ℝ), Real.log_inv, neg_div]
  rw [hinv]
  exact ⟨neg_le_neg h.2, neg_le_neg h.1⟩

end C3c.Lower.LogBounds
