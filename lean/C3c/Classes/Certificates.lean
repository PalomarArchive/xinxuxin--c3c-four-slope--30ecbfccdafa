module

public import C3c.Classes.Gaussian
public import C3c.Classes.LogBounds
public import C3c.Classes.Transfer

/-! Three exact weight rows. All slope, curvature and rounding comparisons
are rational. The only transcendental comparisons use LogBounds. -/

@[expose] public section

noncomputable section
namespace C3c.Classes
open Real

def row (r c V : ℝ) : Weights :=
  ⟨r, (1+r-3/(5+4*V))/2, (1+r+3/(5+4*V))/2, c, r-c⟩

def binary : Weights := row (1183380503399/500000000000) 1 0.142345877

def product : Weights :=
  let r := (333896042411/125000000000 : ℝ)
  row r (r/3) (-0.027364945)

def excess : Weights :=
  let r := (734435464403/265564535597 : ℝ)
  ⟨r, (1+r)/2, (1+r)/2, r/3, 2*r/3⟩

lemma binary_weights : binary.admissible ∧
    (1 + 2*binary.r)/(1+binary.r) < 1.702978620110 := by
  norm_num [Weights.admissible, binary, row]

lemma product_weights : product.admissible ∧
    (1 + 2*product.r)/(1+product.r) < 1.727607151844 := by
  norm_num [Weights.admissible, product, row]

lemma excess_weights : excess.admissible ∧
    (1 + 2*excess.r)/(1+excess.r) = 1.734435464403 := by
  norm_num [Weights.admissible, excess]

lemma log_three : log 3 = log (3/2) + log 2 := by
  rw [log_div (by norm_num) (by norm_num), sub_add_cancel]

lemma product_coefficient :
    let α := (2-product.a)/(3-product.r)
    3*α-3+(6*α-3)/20 < log₂ 3 := by
  dsimp [log₂]
  apply (lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mpr
  norm_num [product, row]
  linarith only [log_three, logThreeHalves.1, log2_bounds.2]

set_option maxHeartbeats 800000 in
lemma binary_gaussian {u v : ℝ} (h : u^2+v^2 < 1) :
    binary.L (gaussian u v) < -((3-binary.r)/50000) := by
  refine Weights.certified (U := 0) (V := 0.142345877) (k := 0.3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  all_goals norm_num [Weights.F, Weights.du, Weights.dv, Weights.loss, binary, row,
    target, correction, odds, slope, log_one]
  linarith only [binTarget.2, binMinusV.2, binPlusV.2, log2_bounds.1, log2_bounds.2]

set_option maxHeartbeats 800000 in
lemma product_gaussian {u v : ℝ} (h : u^2+v^2 < 1) :
    product.L (gaussian u v) < -((3-product.r)/3 * log₂ 3) := by
  refine Weights.certified (U := 0) (V := -0.027364945) (k := 0.3)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  all_goals norm_num [Weights.F, Weights.du, Weights.dv, Weights.loss, product, row,
    target, correction, odds, slope, log_one]
  have h₂ := log_pos (by norm_num : (1:ℝ)<2)
  have e (x : ℝ) : 2 * log 2 * (x * log₂ 3) = 2 * x * log 3 := by
    unfold log₂
    field_simp
  rw [e]
  linarith only [prodTarget.2, prodMinusV.2, prodPlusV.2, log2_bounds.1, log2_bounds.2,
    log_three, logThreeHalves.2]

set_option maxHeartbeats 1200000 in
lemma excess_gaussian {u v : ℝ} (h : u^2+v^2 < 1) :
    excess.L (gaussian u v) < -((1-excess.r/3)*2) := by
  refine Weights.certified (U := -0.2774113901) (V := -0.0642248527) (k := 0.8)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  all_goals norm_num [Weights.F, Weights.du, Weights.dv, Weights.loss, excess,
    target, correction, odds, slope]
  linarith only [excTarget.2, excMinusV.2, excPlusV.2, excPlusU.2, excMinusU.2,
    excCorrection.2, log2_bounds.1, log2_bounds.2]

end C3c.Classes
