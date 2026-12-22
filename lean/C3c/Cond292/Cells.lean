module

public import C3c.Cond292.Entropy
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

/-! Unit-cell comparison. Integrate a tangent to the exponential on each
half-open unit interval. Its average exponent contains exactly the variance
1/12. Disjointness on a residue fiber then gives a conditional code.
This integrates the noise out before applying the entropy chain rule. -/
noncomputable section
open MeasureTheory Real Set
open scoped Classical
namespace Cond292

def cell (x : ℝ) := Ioc (x-1/2) (x+1/2)

lemma cell_bound (b x : ℝ) :
    exp (-b*(x^2 + 1/12)) ≤ ∫ y in cell x, exp (-b*y^2) := by
  let a := -b*(x^2 + 1/12)
  have hl : x-1/2 ≤ x+1/2 := by linarith
  unfold cell
  rw [← intervalIntegral.integral_of_le hl]
  have hc : IntervalIntegrable (fun y : ℝ => -b*y^2) volume (x-1/2) (x+1/2) :=
    (by fun_prop : Continuous (fun y : ℝ => -b*y^2)).intervalIntegrable _ _
  calc
    _ = ∫ y in (x-1/2)..(x+1/2), exp a * (-b*y^2 + (1-a)) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hc
        intervalIntegrable_const, intervalIntegral.integral_const,
        intervalIntegral.integral_const_mul, integral_pow]
      simp only [smul_eq_mul, Nat.cast_ofNat]
      change exp a = _
      conv_rhs => arg 2; unfold a; norm_num; ring_nf
      ring
    _ ≤ _ := by
      apply intervalIntegral.integral_mono_on hl
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      intro y _
      rw [show -b*y^2 + (1-a) = -b*y^2-a+1 by ring]
      exact (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos a).le).trans
        (by rw [← exp_add, add_sub_cancel])

lemma cell_disjoint {m : ℕ} (hm : 0 < m) (c : ℝ) (x y : ℤ)
    (he : (x : ZMod m) = y) (hne : x ≠ y) :
    Disjoint (cell (x / (m:ℝ) - c)) (cell (y / (m:ℝ) - c)) := by
  have aux (u v : ℤ) (h : (u : ZMod m) = v) (hlt : u < v) :
      (u:ℝ)/m - c + 1/2 ≤ (v:ℝ)/m - c - 1/2 := by
    have h₁ : (m:ℤ) ≤ v-u :=
      Int.le_of_dvd (sub_pos.mpr hlt) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h)
    have h₂ : (m:ℝ) ≤ (v:ℝ)-u := by exact_mod_cast h₁
    have h₃ : 0 < (m:ℝ) := by exact_mod_cast hm
    field_simp
    linarith
  rcases lt_or_gt_of_ne hne with h|h
  · exact Ioc_disjoint_Ioc_of_le (aux x y he h)
  · exact (Ioc_disjoint_Ioc_of_le (aux y x he.symm h)).symm

def cost (b x : ℝ) := log (√(π/b)) + b*(x^2 + 1/12)

lemma cell_sum {m : ℕ} (hm : 0 < m) {b : ℝ} (hb : 0 < b) (c : ℝ)
    (s : Finset ℤ) (hs : ∀ x ∈ s, ∀ y ∈ s, (x : ZMod m) = y) :
    ∑ x ∈ s, exp (-cost b (x / (m:ℝ) - c)) ≤ 1 := by
  let f (y : ℝ) := exp (-b*y^2)
  let I (x : ℤ) := cell (x / (m:ℝ) - c)
  have hi : Integrable f volume := integrable_exp_neg_mul_sq hb
  have h₀ : 0 < √(π/b) := by positivity
  rw [← mul_le_mul_iff_right₀ h₀, mul_one, Finset.mul_sum]
  calc
    _ ≤ ∑ x ∈ s, ∫ y in I x, f y := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [← exp_log h₀, ← exp_add, cost, show ∀ a d : ℝ, a + -(a+d) = -d by intros; ring,
        ← neg_mul]
      exact cell_bound _ _
    _ = ∫ y in ⋃ x ∈ s, I x, f y := by
      symm
      exact integral_biUnion_finset s (fun _ _ => measurableSet_Ioc)
        (fun x hx y hy hne => cell_disjoint hm c x y (hs x hx y hy) hne)
        fun _ _ => hi.integrableOn
    _ ≤ ∫ y, f y := setIntegral_le_integral hi (Filter.Eventually.of_forall fun y => (exp_pos _).le)
    _ = _ := integral_gaussian b

namespace Law
variable {Ω B : Type} [Fintype Ω] (μ : Law Ω) {L : ℕ}

/-- Conditional subadditivity by exposing the coordinates one by one. -/
lemma cond_vec (U : Ω → Vec L) (G : Ω → B) :
    μ.cond U G ≤ ∑ j, μ.cond (fun i => U i j) G := by
  let u (s : Finset (Fin L)) (i : Ω) (j : Fin L) := if j ∈ s then U i j else 0
  have aux (s : Finset (Fin L)) :
      μ.cond (u s) G ≤ ∑ j ∈ s, μ.cond (fun i => U i j) G := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, cond, sub_nonpos]
      apply μ.H_le
      intro i j h
      simp [u,h]
    | @insert j s hj ih =>
      let g i := (u s i, G i)
      have h := μ.cond_le (fun i => U i j) g G (fun i k h => congrArg Prod.snd h)
      have he : μ.H (fun i => (u (insert j s) i, G i)) ≤ μ.H (fun i => (U i j, g i)) := by
        apply μ.H_le
        intro i k h
        obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
        obtain ⟨h₃,h₄⟩ := Prod.mk.inj h₂
        refine Prod.ext (funext fun l => ?_) h₄
        by_cases hlj : l = j
        · simp [u, hlj, h₁]
        · simpa [u, hlj] using congrFun h₃ l
      rw [Finset.sum_insert hj]
      unfold cond at *
      dsimp only [g] at h he
      linarith
  simpa [u] using aux Finset.univ

lemma cond_cell (U : Ω → ℤ) (G : Ω → B) (c : Ω → ℝ)
    {m : ℕ} (hm : 0 < m) {b : ℝ} (hb : 0 < b)
    (hc : ∀ i j, G i = G j → c i = c j)
    (hr : ∀ i j, G i = G j → (U i : ZMod m) = U j) :
    μ.cond U G ≤ μ.E fun i => cost b (U i / (m:ℝ) - c i) := by
  apply μ.code_bound U G _ (fun j x => exp (-cost b (x / (m:ℝ) - c j)))
  · intro i j h
    rw [hc i j h]
  · intro j
    apply cell_sum hm hb (c j)
    intro x hx y hy
    let : DecidableEq ℤ := Classical.typeDecidableEq _
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    exact hr i k ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm)

def normal (v : ℝ) := 1/2 * log (2 * π * exp 1 * v)

lemma cond_gaussian (m : Moduli L) (U : Ω → Vec L) (G : Ω → B)
    (c : Fin L → Ω → ℝ) (v : ℝ) (hv : 0 < v)
    (hc : ∀ j i k, G i = G k → c j i = c j k)
    (hr : ∀ i k, G i = G k → residue m (U i) = residue m (U k))
    (hs : (∑ j, μ.E fun i => (scaled m U j i - c j i)^2) + L * (1/12:ℝ) ≤ L * v) :
    μ.cond U G ≤ L * normal v := by
  let b := 1/(2*v)
  have hb : 0 < b := by unfold b; positivity
  have he : log (√(π/b)) + b*v = normal v := by
    rw [log_sqrt (by positivity), normal, show 2*π*exp 1*v = π/b * exp 1 by
      unfold b; field_simp, log_mul (by positivity) (by positivity), log_exp]
    have : b*v = 1/2 := by unfold b; field_simp
    linarith
  apply le_trans (μ.cond_vec U G)
  calc
    _ ≤ ∑ j, μ.E (fun i => cost b (scaled m U j i - c j i)) :=
      Finset.sum_le_sum fun j _ => μ.cond_cell (fun i => U i j) G (c j) (m j).property hb
        (hc j) (fun i k h => congrFun (hr i k h) j)
    _ = L * log (√(π/b)) + b * ((∑ j, μ.E fun i => (scaled m U j i - c j i)^2) +
          L * (1/12:ℝ)) := by
      simp only [cost, μ.E_add, μ.E_mul, μ.E_const, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ _ := by rw [← he]; linarith only [mul_le_mul_of_nonneg_left hs hb.le]

end Law
end Cond292
