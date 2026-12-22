module

public import C3c.Classes.Defs

/-! Hash comparison and addition of the Gaussian contribution. -/

@[expose] public section

noncomputable section
namespace C3c.Classes
namespace Weights

def admissible (w : Weights) :=
  0 < w.r ∧ 0 ≤ w.a ∧ 0 ≤ w.b ∧ 0 ≤ w.c ∧ 0 ≤ w.d ∧
    w.a + w.b + w.c + w.d = 1 + 2 * w.r

lemma compare {w : Weights} (hw : w.admissible) {P : Profile}
    (h : w.L P < 0) (hd : P.D > P.M) (hj : 2 * P.M > P.J) :
    P.rate < (1 + 2 * w.r) / (1 + w.r) := by
  obtain ⟨hr, ha, hb, hc, hd', he⟩ := hw
  have h₁ : P.s ≤ P.M := le_max_of_le_left (le_max_left ..)
  have h₂ : P.t ≤ P.M := le_max_of_le_left (le_max_right ..)
  have h₃ : P.plus ≤ P.M := le_max_of_le_right (le_max_left ..)
  have h₄ : P.minus ≤ P.M := le_max_of_le_right (le_max_right ..)
  apply (div_lt_div_iff₀ (show 0 < P.M + P.D - P.J by linarith)
    (show 0 < 1 + w.r by linarith)).mpr
  unfold L at h
  linarith only [h, mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb,
    mul_le_mul_of_nonneg_left h₃ hc, mul_le_mul_of_nonneg_left h₄ hd', congrArg (· * P.M) he]

lemma transfer {w : Weights} (hw : w.admissible) {P : Profile} {m : ℕ} {u v K : ℝ}
    (hm : 1 ≤ m) (hR : w.L P ≤ K * m) (hG : w.L (gaussian u v) < -K)
    (hd : (lift P m u v).D > (lift P m u v).M)
    (hj : 2 * (lift P m u v).M > (lift P m u v).J) :
    (lift P m u v).rate < (1 + 2 * w.r) / (1 + w.r) := by
  apply compare hw _ hd hj
  have h : w.L (lift P m u v) = w.L P + m * w.L (gaussian u v) := by
    simp only [L, lift]
    ring
  rw [h]
  have hpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  linarith only [hR, mul_lt_mul_of_pos_left hG hpos]

end Weights
end C3c.Classes
