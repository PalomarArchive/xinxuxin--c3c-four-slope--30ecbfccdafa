module

public import C3c.Classes.FiniteNoise
public import C3c.Classes.Entropy
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! Discrete Gaussian comparison by integrating the entropy tangent over
disjoint unit intervals. No differential entropy formalism is required. -/

@[expose] public section

noncomputable section
namespace C3c.Classes.FiniteNoise
open Real MeasureTheory Set Filter

def box (x : ℝ) := Ioc (x-1/2) (x+1/2)

lemma integrated_tangent (x b : ℝ) {p Z : ℝ} (hp : 0 < p) (hz : 0 < Z) :
    Z * (p * (1 - log Z - log p - b*(x^2 + 1/12))) ≤
      ∫ t in box x, exp (-b*t^2) := by
  have le (t : ℝ) :
      Z * (p * (1 - log Z - log p - b*t^2)) ≤ exp (-b*t^2) := by
    have h := log_le_sub_one_of_pos (div_pos (exp_pos (-b*t^2)) (mul_pos hz hp))
    rw [log_div (exp_pos _).ne' (mul_pos hz hp).ne',log_exp,log_mul hz.ne' hp.ne'] at h
    have g := (le_div_iff₀ (mul_pos hz hp)).mp (le_sub_iff_add_le.mp h)
    linarith only [g]
  have hl : x-1/2 ≤ x+1/2 := by linarith
  unfold box
  rw [← intervalIntegral.integral_of_le hl]
  refine le_trans (le_of_eq ?_) (intervalIntegral.integral_mono_on hl
    (f := fun t => Z * (p * (1 - log Z - log p - b*t^2)))
    (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _) (fun t _ => le t))
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow,smul_eq_mul]
  ring

variable {Ω : Type} [Fintype Ω] (μ : Law Ω)

lemma gaussian_sum (x : Ω → ℝ)
    (hsep : ∀ i j, i ≠ j → Disjoint (box (x i)) (box (x j)))
    {b : ℝ} (hb : 0 < b) :
    ∑ i, (∫ t in box (x i), exp (-b*t^2)) ≤ √(π/b) := by
  have h := integrable_exp_neg_mul_sq hb
  rw [← integral_gaussian, ← integral_biUnion_finset Finset.univ (s := fun i => box (x i))
    (fun _ _ => measurableSet_Ioc) (fun i _ j _ hij => hsep i j hij)
    (fun _ _ => h.integrableOn)]
  conv_rhs => rw [← MeasureTheory.setIntegral_univ (f := fun t => exp (-b*t^2))]
  exact setIntegral_mono_set (t := Set.univ) h.integrableOn
    (Eventually.of_forall fun _ => (exp_pos _).le) (Eventually.of_forall fun _ _ => trivial)

lemma entropy_tangent (x : Ω → ℝ)
    (hsep : ∀ i j, i ≠ j → Disjoint (box (x i)) (box (x j)))
    {b : ℝ} (hb : 0 < b) :
    (∑ i, μ.p i * -log (μ.p i)) ≤ log (√(π/b)) +
      b * ((∑ i, μ.p i * (x i)^2) + 1/12) := by
  let Z := √(π/b)
  have hz : 0 < Z := by unfold Z; positivity
  have h := (Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
    integrated_tangent (x i) b (μ.pos i) hz)).trans (gaussian_sum x hsep hb)
  rw [← Finset.mul_sum] at h
  have ht := (mul_le_mul_iff_right₀ hz).mp (h.trans_eq (mul_one Z).symm)
  have he (i) : μ.p i * (1 - log Z - log (μ.p i) - b*((x i)^2+1/12)) =
      μ.p i * (1-log Z-b/12) + μ.p i * -log (μ.p i) - b * (μ.p i * (x i)^2) := by ring
  simp only [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.sum_mul,← Finset.mul_sum,μ.total] at ht
  unfold Z at ht
  linarith only [ht]

lemma entropy_upper (x : Ω → ℝ)
    (hsep : ∀ i j, i ≠ j → Disjoint (box (x i)) (box (x j))) {v : ℝ}
    (hv : (∑ i, μ.p i * (x i)^2) ≤ v) :
    (∑ i, μ.p i * -log (μ.p i)) ≤ G (v+1/12) * log 2 := by
  let V := v+1/12
  have h₀ : 0 ≤ v := (Finset.sum_nonneg fun i _ =>
    mul_nonneg (μ.pos i).le (sq_nonneg (x i))).trans hv
  have hp : 0 < V := by unfold V; positivity
  have hb : 0 < 1/(2*V) := by positivity
  refine (entropy_tangent μ x hsep hb).trans ?_
  have he := mul_le_mul_of_nonneg_left (add_le_add_left hv (1/12)) hb.le
  refine (add_le_add_right he _).trans (le_of_eq ?_)
  change log (√(π/(1/(2*V)))) + 1/(2*V) * V = G V * log 2
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  unfold G log₂
  rw [log_sqrt (by positivity), show π/(1/(2*V)) = 2*π*V by field_simp,
    show 2*π*exp 1*V = (2*π*V)*exp 1 by ring, log_mul (by positivity) (exp_pos _).ne',log_exp]
  field_simp

end C3c.Classes.FiniteNoise
