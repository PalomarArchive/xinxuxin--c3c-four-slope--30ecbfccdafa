module

public import C3c.Cond292.Independent
public import C3c.Cond292.KT

@[expose] public section

/-! Independent products with identifiable noise. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Cond292.Law
variable {Ω Ψ A : Type} [Fintype Ω] [Fintype Ψ] (μ : Law Ω) (ν : Law Ψ)

def pair : Law (Ω × Ψ) where
  w z := μ.w z.1 * ν.w z.2
  pos _ := mul_pos (μ.pos _) (ν.pos _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [← mul_sum, ν.total, mul_one, μ.total]

lemma pair_left (f : Ω → ℝ) : (μ.pair ν).E (fun z => f z.1) = μ.E f := by
  rw [E, Fintype.sum_prod_type]
  simp only [pair, ← sum_mul, ← mul_sum, ν.total, mul_one]
  rfl

lemma pair_H_left (f : Ω → A) : (μ.pair ν).H (fun z => f z.1) = μ.H f :=
  μ.H_transport _ Prod.fst (μ.pair_left ν) f

lemma pair_mass (f : Ω → A) (z : Ω × Ψ) :
    (μ.pair ν).mass (fun t => (f t.1,t.2)) (f z.1,z.2) = μ.mass f (f z.1) * ν.w z.2 := by
  rw [mass_E, E, Fintype.sum_prod_type, mass, sum_filter, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : f i = f z.1
  · simp [h, pair]
  · simp [h]

lemma pair_info (f : Ω → A) :
    (μ.pair ν).H (fun z => (f z.1,z.2)) - μ.H f =
      (μ.pair ν).E fun z => -log (ν.w z.2) := by
  have h (z : Ω × Ψ) : -log ((μ.pair ν).mass (fun t => (f t.1,t.2)) (f z.1,z.2)) =
      -log (μ.mass f (f z.1)) + -log (ν.w z.2) := by
    rw [pair_mass, log_mul (μ.mass_pos f _).ne' (ν.pos _).ne', neg_add]
  unfold H
  simp only [h]
  rw [E_add, μ.pair_left ν (fun i => -log (μ.mass f (f i))), add_sub_cancel_left]

def normalize (w : Ω → ℝ) (hp : ∀ i, 0 < w i) (ht : 0 < ∑ i, w i) : Law Ω where
  w i := w i / ∑ j, w j
  pos i := div_pos (hp i) ht
  total := by simp only [div_eq_mul_inv, ← sum_mul, mul_inv_cancel₀ ht.ne']

lemma normalize_info (w : Ω → ℝ) (hp : ∀ i, 0 < w i) (ht : 0 < ∑ i, w i)
    (L : ℕ) (x : Fin L → Ω) :
    -log (((normalize w hp ht).iid L).w x) =
      L*log (∑ i, w i) + ∑ j, -log (w (x j)) := by
  unfold iid normalize
  dsimp only
  rw [log_prod (fun i _ => (div_pos (hp (x i)) ht).ne')]
  simp only [log_div (hp _).ne' ht.ne', sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, sum_neg_distrib]
  ring

end Cond292.Law
