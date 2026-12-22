module

public import C3c.Cond292.Partition

@[expose] public section

/-! Quantitative control of the smoothing and bounded residue errors.
A fixed enlargement of the reference variance absorbs the cross term. -/
noncomputable section
open Real Finset
namespace Cond292

def Wide (a : ℝ) := 100000000000000 ≤ a ∧ 10000000 ≤ partition a

lemma Wide.eventual {a : ℝ} (ha : 0 < a) :
    ∃ K₀ : ℝ, ∀ K ≥ K₀, Wide (K^2*a) := by
  let x := 100000000000000/a
  let y := 10000000^2/(2*π*a)
  refine ⟨max 1 (max x y), fun K h => ?_⟩
  simp only [max_le_iff] at h
  have hK : K ≤ K^2 := by nlinarith [h.1]
  refine ⟨(div_le_iff₀ ha).mp (h.2.1.trans hK), le_sqrt_of_sq_le ?_⟩
  have ht := (div_le_iff₀ (show 0 < 2*π*a by positivity)).mp (h.2.2.trans hK)
  linarith

lemma reference_loss {a : ℝ} (ha : Wide a) :
    log (partition (1.000001*a)) ≤ log (partition a - 6) + 0.000002 := by
  have ha' : 0 < a := by linarith [ha.1]
  have h : 0 < partition a - 6 := by linarith [ha.2]
  have hp : 0 < partition (1.000001*a) := by unfold partition; positivity
  have he : partition (1.000001*a) = √1.000001 * partition a := by
    unfold partition
    rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 1.000001)]
    congr 1
    ring
  have hb : √1.000001 ≤ 1.000001 := by
    rw [sqrt_le_iff]
    norm_num
  have hq : partition (1.000001*a) / (partition a - 6) ≤ 1.000002 := by
    rw [div_le_iff₀ h, he]
    linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ partition a by linarith [ha.2]), ha.2]
  have ht := log_le_sub_one_of_pos (div_pos hp h)
  rw [log_div hp.ne' h.ne'] at ht
  linarith

lemma reference_bound {a v N x : ℝ} (ha : Wide a) (hv : 0 < v) (hn : 0 ≤ N)
    (he : N*v ≤ 1.000001*x + N*5000000) :
    N * Law.normal v ≤ N*(log (partition a - 6) + 0.000003) + x/(2*a) := by
  have ha' : 0 < a := by linarith [ha.1]
  have h₁ := normal_tangent hv (show 0 < 1.000001*a by positivity)
  have h₂ := reference_loss ha
  have h₃ : N*(v/(2*(1.000001*a))) ≤ 0.000001*N + x/(2*a) := by
    field_simp
    linarith only [he, mul_le_mul_of_nonneg_left ha.1 hn, hn]
  linarith only [mul_le_mul_of_nonneg_left h₁ hn, mul_le_mul_of_nonneg_left h₂ hn, h₃]

namespace Law
variable {Ω : Type} [Fintype Ω] (μ : Law Ω)

/-- The centered second moment is bounded by the second moment about zero. -/
lemma center_sq (f : Ω → ℝ) : (μ.E fun i => μ.center f i ^ 2) ≤ μ.E fun i => f i ^ 2 := by
  have he : (μ.E fun i => μ.center f i ^ 2) =
      μ.E (fun i => f i ^ 2 - (2 * μ.E f)*f i + μ.E f ^ 2) := by
    apply congrArg μ.E
    funext i
    unfold center
    ring
  rw [he, E_add, E_const, E_sub, E_mul]
  nlinarith [sq_nonneg (μ.E f)]

lemma perturbed (f g z : Ω → ℝ) (a b : ℝ) (h : ∀ i, |a*f i + b*g i - z i| ≤ 2) :
    (μ.E fun i => (a * μ.center f i + b * μ.center g i)^2) ≤
      1.000001 * (μ.E fun i => z i ^ 2) + 4000004 := by
  let u i := a*f i + b*g i
  have he : (fun i => a * μ.center f i + b * μ.center g i) = μ.center u := by
    funext i
    unfold center u
    rw [E_add, E_mul, E_mul]
    ring
  simp only [congrFun he]
  apply le_trans (μ.center_sq u)
  rw [← E_mul, ← μ.E_const 4000004, ← E_add]
  apply μ.E_mono
  intro i
  have hd : (u i - z i)^2 ≤ 2^2 := sq_le_sq.mpr (by simpa [u] using h i)
  linarith only [hd, sq_nonneg (z i - 1000000*(u i-z i))]

variable {L : ℕ} (m : Moduli L) (S T : Ω → Vec L)

/-- Cell-smoothed energy of an affine row of the lift. -/
lemma energy_lift (hL : 0 < L) (a b t : ℝ) (z : Fin L → Ω → ℝ)
    (h : ∀ j i, |a*scaled m S j i + b*scaled m T j i - z j i| ≤ 2)
    (ht : (a^2+b^2)/12 + t ≤ 1) :
    L*((μ.sigma m S T).form a b + t) ≤
      1.000001 * (∑ j, μ.E fun i => z j i ^ 2) + L * (5000000:ℝ) := by
  have he := sum_le_sum (s := univ) (fun j _ =>
    μ.perturbed (scaled m S j) (scaled m T j) (z j) a b (h j))
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at he
  rw [mul_add, ← μ.energy_eq hL m S T, energy]
  linarith only [he, mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) L),
    Nat.cast_nonneg (α := ℝ) L]

end Law
end Cond292
