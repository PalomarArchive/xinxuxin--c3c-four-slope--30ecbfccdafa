module

public import C3c.Lower.Vector
public import C3c.Lower.Corollary

@[expose] public section
/-! Amplification in profile notation, including exponents below one.
The typical-set argument allows arbitrary real probability weights. -/
noncomputable section
namespace C3c.Lower.Amp
open Noise

theorem weaker_sets {c b : ℝ} (hc : c ≤ b) (h : SetBound b) : SetBound c := by
  intro n
  obtain ⟨A,B,G,hg,hn,hi,hd⟩ := h (max n 1)
  have hN : 1 ≤ (size A B G : ℝ) := by
    exact_mod_cast (le_max_right _ _).trans hn
  exact ⟨A,B,G,hg,(le_max_left _ _).trans hn,hi,
    (Real.rpow_le_rpow_of_exponent_le hN hc).trans hd⟩

variable {ι : Type*} [Fintype ι]
/-- L-Amp. The law in the entropy conclusion is obtained from a uniform
graph law by `entropy_of_sets`. Its strict positivity requires c > 0. -/
theorem amplify_profile (μ : Law ((ι → ℤ) × (ι → ℤ)))
    (h : (profile μ).M < (profile μ).D) {c : ℝ}
    (hc : c < Φ (profile μ).M (profile μ).D (profile μ).J) :
    SetBound c ∧ (0 < c → EntropyBound c) := by
  let P := profile μ
  change P.M < P.D at h
  change c < Φ P.M P.D P.J at hc
  have ht (F : Test) : H μ (fun i => testVec F i.1 i.2) ≤ P.M := by
    cases F
    · exact le_max_of_le_left (le_max_left P.s P.t)
    · exact le_max_of_le_left (le_max_right P.s P.t)
    · exact le_max_of_le_right (le_max_left P.plus P.minus)
    · exact le_max_of_le_right (le_max_right P.plus P.minus)
  have hj : P.J ≤ 2*P.M := by
    have he := μ.H_pair_le Prod.fst Prod.snd
    change H μ id ≤ P.s + P.t at he
    rw [Law.H_id] at he
    have hs : P.s ≤ P.M := ht .s
    have ht' : P.t ≤ P.M := ht .t
    exact he.trans (by linarith)
  have hd : 0 < P.M + P.D - P.J := by linarith
  have ha : 1 < Φ P.M P.D P.J := (phi_gt hd).mpr (by linarith)
  have hb : Φ P.M P.D P.J ≤ 2 := (div_le_iff₀ hd).mpr (by linarith)
  obtain ⟨b,hb₁,hb₂⟩ := exists_between (max_lt ha hc)
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hb₁
  have h₃ := (phi_gt hd).mp hb₂
  have hjid : P.J = H μ (fun p => (p.1,p.2)) := (μ.H_id).symm
  rw [hjid] at h₃
  have hs := amplify_vectors μ Prod.fst Prod.snd h₁ (hb₂.trans_le hb) (fun F =>
    (mul_le_mul_of_nonneg_left (ht F) (by linarith : 0 ≤ b)).trans_lt h₃)
  have hs' := weaker_sets h₂.le hs
  exact ⟨hs',fun hp => entropy_of_sets hp hs'⟩

end C3c.Lower.Amp
