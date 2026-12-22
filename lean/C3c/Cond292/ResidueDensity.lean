module

public import C3c.Cond292.Cube
public import C3c.Cond292.Uniform
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! The residue entropy budget for the mixed-modulus table.
The bit string need not be uniform, and digits need not be independent.
Only the number of nonzero digits in the i-column matters. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Cond292.Law

variable {Ω : Type} [Fintype Ω] (μ : Law Ω)

/-- A fixed three-letter code for the sparse i-column. -/
def digitWeight (z : ℤ) : ℝ := if z = 0 then 0.999998 else 0.000001

lemma digit_cost (z : ℤ) :
    -log (digitWeight z) ≤ 0.00000201 + 14 * (if z ≠ 0 then 1 else 0) := by
  rw [← log_inv]
  by_cases hz : z = 0
  · subst z
    apply le_trans (log_le_sub_one_of_pos (by norm_num [digitWeight]))
    norm_num [digitWeight]
  · have h : (digitWeight z)⁻¹ ≤ (2:ℝ)^20 := by norm_num [digitWeight, hz]
    apply le_trans (log_le_log (by norm_num [digitWeight,hz]) h)
    rw [log_pow]
    norm_num [hz]
    linarith [log_two_lt_d9]

lemma digit_bound (f : Ω → ℤ) (hf : ∀ i, f i ∈ ({-1,0,1} : Finset ℤ)) :
    μ.cond f (fun _ => ()) ≤
      μ.E fun i => 0.00000201 + 14 * (if f i ≠ 0 then 1 else 0) := by
  apply le_trans _ (μ.E_mono fun i => digit_cost (f i))
  apply μ.code_bound _ _ _ (fun _ => digitWeight)
  · intro i j _
    rw [neg_neg, exp_log (by unfold digitWeight; split <;> norm_num)]
  · intro j
    have he : ∑ a ∈ ({-1,0,1} : Finset ℤ), digitWeight a = 1 := by norm_num [digitWeight]
    apply le_trans _ he.le
    apply sum_le_sum_of_subset_of_nonneg
    · intro a ha
      let : DecidableEq ℤ := fun x y => Classical.propDecidable (x = y)
      obtain ⟨i,_,rfl⟩ := mem_image.mp ha
      exact hf i
    · intro a _ _
      unfold digitWeight
      split <;> norm_num

lemma digit_vector {n : ℕ} (d : Ω → Vec n) (hd : ∀ i j, d i j ∈ ({-1,0,1} : Finset ℤ))
    (hrare : ∀ i, ((univ.filter fun j => d i j ≠ 0).card:ℝ) ≤ 0.00000171*n) :
    μ.H d ≤ 0.00002595 * n := by
  have hz : μ.H (fun _ => ()) = 0 := by simp [H, mass, μ.total, E]
  have hf : μ.H (fun i => (d i, ())) = μ.H d := μ.H_eq fun i j => by simp
  have h := μ.cond_vec d (fun _ => ())
  rw [cond, hf, hz, sub_zero] at h
  apply h.trans
  let c (j : Fin n) (i : Ω) := (0.00000201:ℝ) + 14 * (if d i j ≠ 0 then 1 else 0)
  apply le_trans (b := ∑ j, μ.E (c j))
  · exact sum_le_sum fun j _ => μ.digit_bound _ (fun i => hd i j)
  · unfold E
    rw [sum_comm]
    have h₁ (i : Ω) : ∑ j, c j i ≤ 0.00002595 * n := by
      simp only [c, sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, sum_boole]
      linarith only [hrare i]
    have h₂ (i : Ω) : ∑ j, μ.w i * c j i ≤ μ.w i * (0.00002595 * n) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (h₁ i) (μ.pos i).le
    exact (sum_le_sum fun i _ => h₂ i).trans (μ.E_const _).le

/-- The four nonzero i-entries of the denominator-10^18 table. -/
lemma mixed_rare (n : ℕ) :
    ((43036 + 4573659687 + 1699209864359 + 1494832 : ℝ) / 10^18)*n ≤ 0.00000171*n := by
  gcongr
  norm_num

lemma H_card_univ {A : Type} [Fintype A] (f : Ω → A) :
    μ.H f ≤ log (Fintype.card A) := by
  apply (μ.H_card f).trans
  have hpos : (univ.image f).Nonempty := by
    by_contra! he
    have h : (univ : Finset Ω) = ∅ := by simpa using he
    have ht := μ.total
    rw [h, sum_empty] at ht
    exact zero_ne_one ht
  exact log_le_log (Nat.cast_pos.mpr (card_pos.mpr hpos)) (Nat.cast_le.mpr (card_le_univ _))

/-- The r3 mixed-modulus density bound for any realization of the digit type. -/
lemma mixed_density {n L : ℕ} (m : Moduli L) (S : Ω → Vec L)
    (b : Ω → Fin n → Bool) (d : Ω → Vec n)
    (hd : ∀ i j, d i j ∈ ({-1,0,1} : Finset ℤ))
    (hrare : ∀ i, ((univ.filter fun j => d i j ≠ 0).card:ℝ) ≤
      ((43036 + 4573659687 + 1699209864359 + 1494832 : ℝ) / 10^18)*n)
    (hr : ∀ i j, b i = b j → d i = d j → residue m (S i) = residue m (S j))
    (hL : 1.821457291947134349 * (n:ℝ) ≤ L) :
    μ.H (residue m ∘ S) ≤ 0.38056 * L := by
  have h₁ : μ.H (residue m ∘ S) ≤ μ.H (fun i => (b i, d i)) :=
    μ.H_le fun i j h => hr i j (Prod.mk.inj h).1 (Prod.mk.inj h).2
  have h₂ : μ.H b ≤ (n:ℝ) * log 2 := by
    simpa [log_pow] using μ.H_card_univ b
  have h₃ := μ.digit_vector d hd (fun i => (hrare i).trans (mixed_rare n))
  linarith only [h₁, μ.joint_le b d, h₂, h₃, hL, Nat.cast_nonneg (α := ℝ) n,
    mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) n)]

end Cond292.Law
