module

public import C3c.Classes.Product

/-! A distribution-free entropy bound for the correction strings. Symbols
0, 1, 2, 3 encode the corrections 0, 1, 2, −1. -/

@[expose] public section

noncomputable section
namespace C3c.Classes
open Real

def price (x : Fin 4) : ℕ := if x = 0 then 0 else if x = 1 then 19 else 35

def digitMass (x : Fin 4) : ℝ :=
  if x = 0 then 1-(2^19)⁻¹-2*(2^35)⁻¹ else (2^(price x))⁻¹

lemma digit_pos (x : Fin 4) : 0 < digitMass x := by
  unfold digitMass
  split
  · norm_num
  · positivity

lemma digit_total : ∑ x, digitMass x = 1 := by
  norm_num [Fin.sum_univ_succ,digitMass,price]

lemma digit_cost (x : Fin 4) : -log₂ (digitMass x) ≤ 0.0000028 + price x := by
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  by_cases hx : x = 0
  · subst x
    have hh := log_le_sub_one_of_pos (inv_pos.mpr (digit_pos 0))
    rw [log_inv] at hh
    unfold log₂
    rw [← neg_div]
    apply (div_le_iff₀ h₂).mpr
    norm_num [digitMass,price] at hh ⊢
    linarith only [hh,log2_bounds.1]
  · rw [digitMass,ite_eq_right hx]
    unfold log₂
    rw [log_inv,log_pow,neg_div,mul_div_cancel_right₀ _ h₂.ne']
    linarith

variable {Ω : Type} [Fintype Ω] (μ : Law Ω) {n : ℕ}

lemma correction_entropy (U : Ω → Fin n → Fin 4)
    (h : ∀ i, (∑ j, price (U i j)) * 10^7 ≤ n * 332) :
    μ.H U ≤ 0.000036 * n := by
  let q := fun x : Fin n → Fin 4 => ∏ j, digitMass (x j)
  have hp (x) : 0 < q x := Finset.prod_pos (fun j _ => digit_pos _)
  have ht : ∑ x, q x = 1 := by
    rw [show (∑ x, q x) = ∏ _j : Fin n, ∑ x, digitMass x from
      (Fintype.prod_sum (fun _ : Fin n => digitMass)).symm]
    simp [digit_total]
  refine (μ.gibbs U q (fun x => (hp x).le) (fun i => hp (U i)) ht).trans ?_
  have he (i) : -log₂ (q (U i)) ≤ 0.000036 * n := by
    have hx : -log₂ (q (U i)) = ∑ j, -log₂ (digitMass (U i j)) := by
      unfold q log₂
      rw [log_prod (fun j _ => (digit_pos _).ne')]
      simp only [div_eq_mul_inv,Finset.sum_mul,Finset.sum_neg_distrib]
    rw [hx]
    refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => digit_cost (U i j))).trans ?_
    have hc : (∑ j, (price (U i j) : ℝ)) * 10^7 ≤ (n:ℝ) * 332 := by exact_mod_cast h i
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    linarith
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (he i) (μ.pos i).le)).trans ?_
  rw [← Finset.sum_mul,μ.total,one_mul]

end C3c.Classes
