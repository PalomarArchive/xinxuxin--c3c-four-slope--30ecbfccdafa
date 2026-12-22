module

public import C3c.Cond292.Stability
public import C3c.Cond292.Gibbs

@[expose] public section

/-! Arbitrarily small error for a fixed residue law. The entropy of the
Gibbs law already contains its quadratic energy. Comparing to a slightly
wider Gaussian absorbs all bounded shifts, without a moment limit. -/
noncomputable section
open Real Finset
namespace Cond292

def model (a b r : ℝ) : Cov := ⟨a, b + r^2*a, r*a⟩

lemma model_det (a b r : ℝ) : (model a b r).det = a*b := by
  unfold model Cov.det
  ring

lemma model_joint {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    (model a b r).gJ = log (partition a) + log (partition b) + 1 := by
  have h₁ := normal_partition a ha
  have h₂ := normal_partition b hb
  have hπ : 2*π*exp 1 ≠ 0 := by positivity
  unfold Law.normal at h₁ h₂
  rw [log_mul hπ ha.ne'] at h₁
  rw [log_mul hπ hb.ne'] at h₂
  rw [Cov.gJ, model_det, log_mul ha.ne' hb.ne']
  linarith

lemma model_trace (C : Cov) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℝ) :
    C.traceAgainst (model a b r) = C.a/a + C.form (-r) 1/b := by
  rw [Cov.traceAgainst, model_det]
  dsimp only [model, Cov.form]
  field_simp
  ring

structure Large (a e : ℝ) : Prop where
  wide : Wide a
  mass : 6 ≤ e*(partition a - 6)
  energy : 5 + 4/e ≤ e*a

lemma Large.eventual {a e : ℝ} (ha : 0 < a) (he : 0 < e) :
    ∃ K₀ : ℝ, ∀ K ≥ K₀, Large (K^2*a) e := by
  obtain ⟨w,hw⟩ := Wide.eventual ha
  let x := ((5 + 4/e)/e)/a
  let y := (6/e+6)^2/(2*π*a)
  refine ⟨max w (max 1 (max x y)), fun K h => ?_⟩
  simp only [max_le_iff] at h
  have hK : K ≤ K^2 := by nlinarith [h.2.1]
  refine ⟨hw K h.1, ?_, ?_⟩
  · rw [← div_le_iff₀' he, le_sub_iff_add_le]
    apply le_sqrt_of_sq_le
    have ht := (div_le_iff₀ (show 0 < 2*π*a by positivity)).mp (h.2.2.2.trans hK)
    linarith
  · exact (div_le_iff₀' he).mp ((div_le_iff₀ ha).mp (h.2.2.1.trans hK))

lemma Large.log_le {a e : ℝ} (h : Large a e) (he : 0 < e) :
    log (partition ((1+e)*a)) ≤ log (partition a-6) + 2*e := by
  have ht : 0 < partition a - 6 := by linarith [h.wide.2]
  have hp : 0 < partition a := by linarith
  have h₁ := log_le_sub_one_of_pos (div_pos hp ht)
  rw [log_div hp.ne' ht.ne'] at h₁
  have h₂ : partition a / (partition a - 6) ≤ 1 + e := by
    rw [div_le_iff₀ ht]
    linarith only [h.mass]
  have heq : partition ((1+e)*a) = √(1+e)*partition a := by
    unfold partition
    rw [← sqrt_mul (by positivity : 0 ≤ 1+e)]
    congr 1
    ring
  rw [heq, log_mul (by positivity) hp.ne', log_sqrt (by positivity)]
  linarith [log_le_sub_one_of_pos (by positivity : 0 < 1+e)]

namespace Law
variable {Ω : Type} [Fintype Ω] {L : ℕ} (μ : Law Ω) (m : Moduli L) (S T : Ω → Vec L)

lemma perturb (u v z e : ℝ) (he : 0 < e) (h : |u+v-z| ≤ 2) :
    (u+v)^2 ≤ (1+e)*z^2 + (4+4/e) := by
  have hh : (u+v-z)^2 ≤ (2:ℝ)^2 := sq_le_sq.mpr (by simpa using h)
  field_simp
  linarith only [sq_nonneg (e*z-(u+v-z)), mul_le_mul_of_nonneg_left hh he.le, hh]

lemma energy_precision (hL : 0 < L) (u v : ℝ) (z : Fin L → Ω → ℝ)
    (h : ∀ j i, |u*scaled m S j i + v*scaled m T j i - z j i| ≤ 2)
    (huv : (u^2+v^2)/12 ≤ 1) {a e : ℝ} (he : 0 < e) (ha : Large a e) :
    L*((μ.sigma m S T).form u v/((1+e)*a))/2 ≤
      (∑ j, μ.E fun i => z j i ^ 2)/(2*a) + L*e := by
  have aux (j : Fin L) :
      (μ.E fun i => (u*μ.center (scaled m S j) i + v*μ.center (scaled m T j) i)^2) ≤
        (1+e)*(μ.E fun i => z j i ^ 2) + (4+4/e) := by
    let f := scaled m S j
    let g := scaled m T j
    let w i := u*f i + v*g i
    have heq (i) : u*μ.center f i + v*μ.center g i = μ.center w i := by
      unfold center w
      rw [E_add, E_mul, E_mul]
      ring
    simp only [← show f = scaled m S j from rfl, ← show g = scaled m T j from rfl, heq]
    apply le_trans (μ.center_sq w)
    rw [← E_mul, ← μ.E_const (4+4/e), ← E_add]
    exact μ.E_mono fun i => perturb _ _ _ _ he (h j i)
  have hs := sum_le_sum (s := univ) fun j _ => aux j
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  have ha' : 0 < a := by linarith [ha.wide.1]
  have hn := Nat.cast_nonneg (α := ℝ) L
  have hg := μ.energy_eq hL m S T u v
  unfold energy at hg
  field_simp
  linarith only [hg, hs, mul_le_mul_of_nonneg_left huv hn, mul_le_mul_of_nonneg_left ha.energy hn,
    mul_nonneg hn (mul_nonneg he.le ha'.le), mul_nonneg hn (mul_nonneg (sq_nonneg e) ha'.le)]

lemma precision (hL : 0 < L) {a b r t e : ℝ} (he : 0 < e) (ht : 12*e ≤ t^2)
    (ha : Large a e) (hb : Large b e) (hr : |r| ≤ 1) (Z : μ.Noise m S T a b r) :
    μ.Near m S T (model ((1+e)*a) ((1+e)*b) r) t := by
  have ha' : 0 < a := by linarith [ha.wide.1]
  have hb' : 0 < b := by linarith [hb.wide.1]
  have h₁ := μ.energy_precision m S T hL 1 0 Z.x (by simpa using Z.first) (by norm_num) he ha
  have h₂ := μ.energy_precision m S T hL (-r) 1 Z.y (by simpa using Z.second)
    (by nlinarith [sq_abs r, abs_nonneg r]) he hb
  rw [show (μ.sigma m S T).form 1 0 = (μ.sigma m S T).a by simp [Cov.form]] at h₁
  rw [Near, model_joint (by positivity) (by positivity), model_trace _ (by positivity) (by positivity)]
  have hn := Nat.cast_nonneg (α := ℝ) L
  linarith only [Z.entropy, h₁, h₂, mul_le_mul_of_nonneg_left ht hn,
    mul_le_mul_of_nonneg_left (ha.log_le he) hn, mul_le_mul_of_nonneg_left (hb.log_le he) hn]

end Law
end Cond292
