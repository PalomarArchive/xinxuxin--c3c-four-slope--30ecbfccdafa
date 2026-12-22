module

public import C3c.Lower.Subadditivity

@[expose] public section

/-! Entropy of independent finite observations, including finite powers. -/
noncomputable section
namespace C3c.Law
open Finset
open scoped Classical
variable {α β δ ε : Type*} (μ : Law α) (ν : Law β)

theorem prob_avg (f : α → δ) (d : δ) :
    μ.prob f d = μ.avg (fun i => if f i = d then 1 else 0) := by
  simp [prob, avg, sum_filter]

theorem H_precomp (e : α → β) (he : ∀ r : β → ℝ, μ.avg (fun i => r (e i)) = ν.avg r)
    (f : β → δ) : H μ (fun i => f (e i)) = H ν f := by
  have hp (d : δ) : μ.prob (fun i => f (e i)) d = ν.prob f d := by
    rw [prob_avg, prob_avg]
    exact he (fun j => if f j = d then 1 else 0)
  apply mul_right_cancel₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [H_log, H_log]
  simp_rw [hp]
  exact congrArg Neg.neg (he (fun j => Real.log (ν.prob f (f j))))

theorem prob_prod (f : α → δ) (g : β → ε) (d : δ) (e : ε) :
    (μ.prod ν).prob (fun p => (f p.1,g p.2)) (d,e) = μ.prob f d * ν.prob g e := by
  rw [prob_avg, prob_avg, prob_avg, ← avg_cross]
  apply avg_congr
  intro p _
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

theorem H_product (f : α → δ) (g : β → ε) :
    H (μ.prod ν) (fun p => (f p.1,g p.2)) = H μ f + H ν g := by
  apply mul_right_cancel₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [add_mul, H_log, H_log, H_log, ← neg_add, ← μ.avg_fst ν, ← μ.avg_snd ν, ← avg_add]
  congr 1
  apply avg_congr
  intro p hp
  rw [prob_prod]
  exact Real.log_mul (μ.prob_pos _ (mem_image_of_mem f (mem_product.mp hp).1)).ne'
    (ν.prob_pos _ (mem_image_of_mem g (mem_product.mp hp).2)).ne'

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

def iid : Law (ι → α) where
  support := Fintype.piFinset fun _ => μ.support
  mass p := ∏ i, μ.mass (p i)
  positive p hp := prod_pos fun i _ => μ.positive _ (Fintype.mem_piFinset.mp hp i)
  outside p hp := by
    rw [Fintype.mem_piFinset] at hp
    obtain ⟨i,hi⟩ := not_forall.mp hp
    exact prod_eq_zero (mem_univ i) (μ.outside _ hi)
  total := by
    rw [sum_prod_piFinset μ.support (fun (_ : ι) a => μ.mass a)]
    simp [μ.total]

variable {ι}

theorem avg_independent (f : ι → α → ℝ) :
    (μ.iid ι).avg (fun p => ∏ i, f i (p i)) = ∏ i, μ.avg (f i) := by
  simp only [avg, iid, ← prod_mul_distrib]
  exact sum_prod_piFinset μ.support (fun i a => μ.mass a * f i a)

theorem avg_coord (i : ι) (f : α → ℝ) :
    (μ.iid ι).avg (fun p => f (p i)) = μ.avg f := by
  have h := μ.avg_independent (fun j a => if j = i then f a else 1)
  have he (j : ι) : μ.avg (fun a => if j = i then f a else 1) =
      if j = i then μ.avg f else 1 := by
    by_cases hj : j = i <;> simp [hj, avg_const]
  simp only [he, prod_ite_eq', mem_univ, ↓reduceIte] at h
  exact h

theorem prob_iid (f : α → δ) (x : ι → δ) :
    (μ.iid ι).prob (fun p i => f (p i)) x = ∏ i, μ.prob f (x i) := by
  simp only [prob_avg]
  rw [← avg_independent]
  refine avg_congr _ fun p _ => ?_
  simp [prod_ite_zero, funext_iff]

omit [DecidableEq ι] in
theorem avg_sum (f : ι → α → ℝ) :
    μ.avg (fun p => ∑ i, f i p) = ∑ i, μ.avg (f i) := by
  simp only [avg, mul_sum]
  rw [sum_comm]

theorem H_iid (f : α → δ) :
    H (μ.iid ι) (fun p i => f (p i)) = (Fintype.card ι : ℝ) * H μ f := by
  apply mul_right_cancel₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
  rw [mul_assoc, H_log, H_log, mul_neg]
  congr 1
  calc
    _ = (μ.iid ι).avg (fun p => ∑ i, Real.log (μ.prob f (f (p i)))) := by
      apply avg_congr
      intro p hp
      rw [μ.prob_iid]
      exact Real.log_prod fun i _ => (μ.prob_pos _ (mem_image_of_mem f
        (Fintype.mem_piFinset.mp hp i))).ne'
    _ = _ := by
      rw [avg_sum (μ.iid ι) (fun (i : ι) p => Real.log (μ.prob f (f (p i))))]
      simp only [μ.avg_coord _ (fun a => Real.log (μ.prob f (f a))),
        sum_const, card_univ, nsmul_eq_mul]

theorem H_le_coordinates (f : α → ι → δ) :
    H μ f ≤ ∑ i, H μ (fun j => f j i) := by
  let part := fun (s : Finset ι) (j : α) (i : ι) => if i ∈ s then some (f j i) else none
  have h (s : Finset ι) : H μ (part s) ≤ ∑ i ∈ s, H μ (fun j => f j i) := by
    induction s using Finset.induction_on with
    | empty =>
      have he : part ∅ = fun _ _ => none := by funext j i; simp [part]
      rw [he, H_const, sum_empty]
    | @insert i s hi ih =>
      rw [sum_insert hi]
      refine le_trans ?_ ((μ.H_pair_le (fun j => f j i) (part s)).trans (add_le_add le_rfl ih))
      apply μ.H_mono
      intro u _ v _ he
      obtain ⟨e,d⟩ := Prod.mk.inj he
      funext l
      by_cases hl : l = i
      · subst l; simp [part,e]
      · simpa only [part, mem_insert, hl, false_or] using congrFun d l
  refine le_trans ?_ (h univ)
  apply μ.H_mono
  intro u _ v _ he
  funext i
  simpa [part] using congrFun he i

end C3c.Law
