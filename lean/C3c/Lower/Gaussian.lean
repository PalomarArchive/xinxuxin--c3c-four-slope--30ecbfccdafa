module

public import C3c.Lower.Entropy
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-!
The scalar version of L-GaussUB. Applying it successively with different
linear predictors suffices for the noise pair. A tangent bound for exp on
each unit cell avoids any appeal to differential entropy.
-/

noncomputable section
namespace C3c.Lower
open Real MeasureTheory Set
open scoped Classical

private theorem cell_bound (a c : ℝ) :
    exp (-a * (c^2+1/12)) ≤ ∫ x in Ioc (c-1/2) (c+1/2), exp (-a*x^2) := by
  let d := -a * (c^2+1/12)
  have h : c-1/2 ≤ c+1/2 := by linarith
  rw [← intervalIntegral.integral_of_le h]
  calc
    _ = ∫ x in c-1/2..c+1/2, exp d * ((1-d) + -a*x^2) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
        (by exact continuous_const.intervalIntegrable _ _)
        (by exact (continuous_const.mul (continuous_id.pow 2)).intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
      simp only [smul_eq_mul, Nat.cast_ofNat]
      unfold d
      ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on h
        (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)
      intro x _
      calc
        _ = exp d * ((-a*x^2-d)+1) := by ring
        _ ≤ exp d * exp (-a*x^2-d) :=
          mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le
        _ = _ := by rw [← exp_add]; congr 1; ring

theorem gaussian_sum (s : Finset ℤ) (m : ℝ) {a : ℝ} (ha : 0 < a) :
    ∑ z ∈ s, exp (-a * (((z : ℝ)-m)^2+1/12)) ≤ √(π/a) := by
  let cell := fun z : ℤ => Ioc ((z:ℝ)-m-1/2) ((z:ℝ)-m+1/2)
  have disj : Set.Pairwise (↑s : Set ℤ) (fun i j => Disjoint (cell i) (cell j)) := by
    intro i _ j _ hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨hli,hui⟩ := hx
    obtain ⟨hlj,huj⟩ := hy
    rcases lt_or_gt_of_ne hij with h|h
    · have hi : (i : ℝ)+1 ≤ j := by exact_mod_cast Int.add_one_le_of_lt h
      linarith
    · have hj : (j : ℝ)+1 ≤ i := by exact_mod_cast Int.add_one_le_of_lt h
      linarith
  have hf := integrable_exp_neg_mul_sq ha
  calc
    _ ≤ ∑ z ∈ s, ∫ x in cell z, exp (-a*x^2) := Finset.sum_le_sum fun z _ => cell_bound _ _
    _ = ∫ x in ⋃ z ∈ s, cell z, exp (-a*x^2) :=
      (integral_biUnion_finset s (s := cell) (fun _ _ => measurableSet_Ioc) disj
        (fun _ _ => hf.integrableOn)).symm
    _ ≤ ∫ x : ℝ, exp (-a*x^2) :=
      setIntegral_le_integral hf (Filter.Eventually.of_forall fun _ => (exp_pos _).le)
    _ = _ := integral_gaussian a

def gaussCost (a m : ℝ) (z : ℤ) :=
  log (√(π/a)) + a * (((z : ℝ)-m)^2 + 1/12)

theorem gaussCost_sum (s : Finset ℤ) (m : ℝ) {a : ℝ} (ha : 0 < a) :
    ∑ z ∈ s, exp (-gaussCost a m z) ≤ 1 := by
  have hp : 0 < √(π/a) := by positivity
  calc
    _ = (∑ z ∈ s, exp (-a * (((z : ℝ)-m)^2+1/12))) / √(π/a) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro z _
      unfold gaussCost
      rw [neg_add, exp_add, exp_neg, exp_log hp, neg_mul, mul_comm, ← div_eq_mul_inv]
    _ ≤ 1 := (div_le_one hp).mpr (gaussian_sum s m ha)

variable {α β δ : Type*}

/-- One step of Gaussian coding. The predictor may be any function of the
side information. We retain a free precision parameter for the carry bound. -/
theorem gauss_code (μ : Law α) (f : α → β) (g : β → δ) (z : β → ℤ)
    (hi : ∀ i j, g i = g j → z i = z j → i = j)
    (m : δ → ℝ) {a : ℝ} (ha : 0 < a) :
    H μ f * log 2 ≤ H μ (g ∘ f) * log 2 + (log (π/a)/2 +
      a * (μ.avg (fun i => ((z (f i) : ℝ) - m (g (f i)))^2) + 1/12)) := by
  have h := μ.conditional_code f g (fun b => gaussCost a (m (g b)) (z b)) (by
    intro d _
    let t := (μ.support.image f).filter (fun b => g b = d)
    have inj : Set.InjOn z (t : Set β) :=
      fun i hi' j hj => hi i j ((Finset.mem_filter.mp hi').2.trans
        (Finset.mem_filter.mp hj).2.symm)
    have hcost := gaussCost_sum (t.image z) (m d) ha
    rw [Finset.sum_image inj] at hcost
    refine le_trans (le_of_eq ?_) hcost
    refine Finset.sum_congr (by ext b; simp [t]) ?_
    intro b hb
    rw [(Finset.mem_filter.mp hb).2])
  unfold gaussCost at h
  rw [μ.avg_add, μ.avg_const, μ.avg_mul, μ.avg_add, μ.avg_const,
    Real.log_sqrt (by positivity)] at h
  exact h

/-- L-GaussUB in dimension one, at a fixed mean squared prediction error. -/
theorem gauss_conditional (μ : Law α) (f : α → β) (g : β → δ) (z : β → ℤ)
    (hi : ∀ i j, g i = g j → z i = z j → i = j)
    (m : δ → ℝ) {v : ℝ} (hv : 0 < v)
    (h : μ.avg (fun i => ((z (f i) : ℝ) - m (g (f i)))^2) + 1/12 ≤ v) :
    H μ f ≤ H μ (g ∘ f) + log₂ (2*π*exp 1*v)/2 := by
  have hp : 0 < 1/(2*v) := by positivity
  have hc := gauss_code μ f g z hi m hp
  have hv' := mul_le_mul_of_nonneg_left h hp.le
  rw [show 1/(2*v)*v = 1/2 by field_simp] at hv'
  have hid : log (2*π*exp 1*v) = log (π/(1/(2*v))) + 1 := by
    rw [show 2*π*exp 1*v = π/(1/(2*v))*exp 1 by field_simp,
      Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  apply le_of_mul_le_mul_right _ h₂
  unfold log₂
  rw [hid, add_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ h₂.ne']
  linarith

end C3c.Lower
