module

public import C3c.Cond292.Average
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section

/-! Independent copies and a finite weak law for a family of real functions. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Cond292.Law
variable {Ω A : Type} [Fintype Ω] (μ : Law Ω)

def iid (b : ℕ) : Law (Fin b → Ω) where
  w x := ∏ i, μ.w (x i)
  pos x := prod_pos fun _ _ => μ.pos _
  total := by
    rw [← Fintype.prod_sum (fun (_ : Fin b) i => μ.w i)]
    simp [μ.total]

lemma iid_succ (b : ℕ) (f : (Fin (b+1) → Ω) → ℝ) :
    (μ.iid (b+1)).E f = μ.E fun x => (μ.iid b).E fun y => f (Fin.cons x y) := by
  simp only [E, iid]
  rw [← (Fin.consEquiv (fun _ : Fin (b+1) => Ω)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [Fin.prod_univ_succ]
  simp [mul_assoc]

lemma iid_mass (b : ℕ) (f : Ω → A) (x : Fin b → Ω) :
    (μ.iid b).mass (fun y => f ∘ y) (f ∘ x) = ∏ i, μ.mass f (f (x i)) := by
  have h (i) : μ.mass f (f (x i)) = ∑ j, if f j = f (x i) then μ.w j else 0 := by
    rw [mass, sum_filter]
  simp only [h]
  rw [Fintype.prod_sum, mass, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases he : f ∘ y = f ∘ x
  · have hf (i) : f (y i) = f (x i) := congrFun he i
    simp [he, hf, iid]
  · have hn : ∃ i, f (y i) ≠ f (x i) := by
      by_contra! h'
      exact he (funext h')
    obtain ⟨i, hi⟩ := hn
    rw [ite_eq_right he, eq_comm]
    exact prod_eq_zero (mem_univ i) (by simp [hi])

def fluct (f : Ω → ℝ) (b : ℕ) (x : Fin b → Ω) :=
  (∑ i, f (x i)) - b * μ.E f

def variance (f : Ω → ℝ) := μ.E fun i => (f i - μ.E f)^2

lemma fluct_succ (b : ℕ) (f : Ω → ℝ) (i : Ω) (x : Fin b → Ω) :
    μ.fluct f (b+1) (Fin.cons i x) = (f i - μ.E f) + μ.fluct f b x := by
  simp [fluct, Fin.sum_univ_succ]
  ring

lemma fluct_mean (b : ℕ) (f : Ω → ℝ) : (μ.iid b).E (μ.fluct f b) = 0 := by
  induction b with
  | zero => simp [fluct, E]
  | succ b ih =>
    rw [iid_succ]
    simp only [fluct_succ, E_add, E_const, ih, add_zero, E_sub, sub_self]

lemma fluct_square (b : ℕ) (f : Ω → ℝ) :
    ((μ.iid b).E fun x => (μ.fluct f b x)^2) = b * μ.variance f := by
  induction b with
  | zero => simp [fluct, E]
  | succ b ih =>
    rw [iid_succ]
    simp only [fluct_succ, add_sq, E_add, E_const, E_mul, fluct_mean, mul_zero, add_zero, ih]
    change μ.variance f + _ = _
    push_cast
    ring

def typical {J : Type} [Fintype J] (f : J → Ω → ℝ) (b : ℕ) (ε : ℝ) :=
  univ.filter fun x => ∀ j, |μ.fluct (f j) b x| ≤ b*ε

lemma typical_mass {J : Type} [Fintype J] (f : J → Ω → ℝ) (b : ℕ) (ε : ℝ)
    (hb : 0 < b) (he : 0 < ε) (h : 2 * ∑ j, μ.variance (f j) ≤ b*ε^2) :
    1/2 ≤ ∑ x ∈ μ.typical f b ε, (μ.iid b).w x := by
  let ν := μ.iid b
  let g (x : Fin b → Ω) := ∑ j, μ.fluct (f j) b x ^ 2
  let d := ((b:ℝ)*ε)^2
  have hd : 0 < d := by unfold d; positivity
  have hg : ν.E g ≤ d/2 := by
    dsimp only [ν, g, d]
    rw [E_sum]
    simp only [fluct_square, ← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) b)]
  have aux (x : Fin b → Ω) :
      ν.w x * d ≤ (if ∀ j, |μ.fluct (f j) b x| ≤ b*ε then ν.w x else 0) * d + ν.w x * g x := by
    split
    · have hx : 0 ≤ g x := sum_nonneg fun _ _ => sq_nonneg _
      exact le_add_of_nonneg_right (mul_nonneg (ν.pos x).le hx)
    · next hn =>
      push Not at hn
      obtain ⟨i,hi⟩ := hn
      have hj : d ≤ μ.fluct (f i) b x ^ 2 := by
        unfold d
        nlinarith [sq_abs (μ.fluct (f i) b x), mul_pos (show (0:ℝ) < b by exact_mod_cast hb) he]
      rw [zero_mul, zero_add]
      exact mul_le_mul_of_nonneg_left (hj.trans
        (single_le_sum (f := fun j => μ.fluct (f j) b x ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ i))) (ν.pos x).le
  have hh := sum_le_sum (s := univ) fun i _ => aux i
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ν.total] at hh
  rw [typical, sum_filter]
  apply le_of_mul_le_mul_right _ hd
  unfold E at hg
  change 1/2 * d ≤ (∑ x, if ∀ j, |μ.fluct (f j) b x| ≤ b*ε then ν.w x else 0) * d
  linarith only [hg, hh]

end Cond292.Law
