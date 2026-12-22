module

public import C3c.Cond292.Lift

@[expose] public section

/-! Wide discrete Gaussian lifts, uniformly over all canonical residue laws.
The Gaussian covariance before truncation and discretization is
[[a, r a], [r a, b + r² a]]. Both a and b scale as the mesh denominator squared. -/
noncomputable section
open Finset Real
namespace Cond292

variable {s : Finset (ℤ × ℤ)} {a b r : ℝ} {L : ℕ}

def Z (a b r : ℝ) (s : Finset (ℤ × ℤ)) := ∑ z : s, gibbs a b r z.val

def discrete (L : ℕ) (hz : 0 < Z a b r s) : Law (Fin L → s) :=
  (Law.normalize (fun z : s => gibbs a b r z.val) (fun _ => gibbs_pos ..) hz).iid L

lemma discrete_info (hz : 0 < Z a b r s) (x : Fin L → s) :
    -log ((discrete L hz).w x) = L*log (Z a b r s) +
      (∑ j, ((x j).val.1:ℝ)^2)/(2*a) +
      (∑ j, ((x j).val.2 - r*(x j).val.1:ℝ)^2)/(2*b) := by
  refine (Law.normalize_info (fun z : s => gibbs a b r z.val) (fun _ => gibbs_pos ..) hz L x).trans ?_
  have he (z : ℤ × ℤ) : -log (gibbs a b r z) =
      (z.1:ℝ)^2*(2*a)⁻¹ + (z.2-r*z.1:ℝ)^2*(2*b)⁻¹ := by
    unfold gibbs bell
    rw [log_mul (exp_pos _).ne' (exp_pos _).ne', log_exp, log_exp]
    ring
  simp only [he, sum_add_distrib, ← sum_mul, Z, div_eq_mul_inv, add_assoc]

variable {Ω : Type} [Fintype Ω] (μ : Law Ω) (m : Moduli L) (R P : Ω → Vec L)

lemma discrete_entropy (hz : 0 < Z a b r s) (hR : Canonical m R) (hP : Canonical m P) :
    let ν := μ.pair (discrete L hz)
    ν.quotientJ m (lift m R Prod.fst) (lift m P Prod.snd) =
      L * log (Z a b r s) + (∑ j, ν.E fun z => ((z.2 j).val.1:ℝ)^2)/(2*a) +
        (∑ j, ν.E fun z => ((z.2 j).val.2 - r*(z.2 j).val.1:ℝ)^2)/(2*b) := by
  dsimp only
  rw [lift_joint m R P μ _ hR hP]
  simp only [discrete_info, Law.E_add, Law.E_const, div_eq_inv_mul, Law.E_mul, Law.E_sum]

def discrete_noise (hz : 0 < Z a b r s) (ha : Wide a) (hb : Wide b) (hr : |r| ≤ 1)
    (hs : (partition a - 6)*(partition b - 6) ≤ Z a b r s)
    (hR : Canonical m R) (hP : Canonical m P) :
    (μ.pair (discrete L hz)).Noise m (lift m R Prod.fst) (lift m P Prod.snd) a b r where
  x j z := (z.2 j).val.1
  y j z := (z.2 j).val.2 - r*(z.2 j).val.1
  first j z := by
    rw [lift_scaled, add_sub_cancel_right]
    exact (Canonical.small m R hR _ _).trans (by norm_num)
  second j z := by
    rw [lift_scaled, lift_scaled]
    have h := abs_add_le (-r*scaled m R j z.1) (scaled m P j z.1)
    have hx := mul_le_mul hr (Canonical.small m R hR z.1 j) (abs_nonneg _) (by norm_num)
    rw [abs_mul, abs_neg] at h
    convert h.trans (show |r| * |scaled m R j z.1| + |scaled m P j z.1| ≤ 2 by
      linarith [Canonical.small m P hP z.1 j]) using 2
    ring
  entropy := by
    rw [discrete_entropy μ m R P hz hR hP]
    have h₁ : 0 < partition a - 6 := by linarith [ha.2]
    have h₂ : 0 < partition b - 6 := by linarith [hb.2]
    have h := log_le_log (mul_pos h₁ h₂) hs
    rw [log_mul h₁.ne' h₂.ne'] at h
    gcongr

/-- C11. All sufficiently broad scales and all sufficiently large finite truncations work. -/
theorem gaussian_lift (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) (hr : |r| ≤ 1)
    (hR : Canonical m R) (hP : Canonical m P) (h₁ : μ.A1 m R) :
    ∃ K₀ : ℝ, ∀ K ≥ K₀, ∃ s : Finset (ℤ × ℤ), ∀ t ⊇ s,
      ∃ hz : 0 < Z (K^2*a) (K^2*b) r t,
      let ν := μ.pair (discrete L hz)
      ν.A1 m (lift m R Prod.fst) ∧ ν.A2 m (lift m R Prod.fst) (lift m P Prod.snd) := by
  obtain ⟨A,hA⟩ := Wide.eventual ha
  obtain ⟨B,hB⟩ := Wide.eventual hb
  refine ⟨max A B, fun K hK => ?_⟩
  have hw := hA K (max_le_iff.mp hK).1
  have hw' := hB K (max_le_iff.mp hK).2
  have h₀ : 0 < partition (K^2*a)-6 := by linarith [hw.2]
  have h₀' : 0 < partition (K^2*b)-6 := by linarith [hw'.2]
  obtain ⟨s,hs⟩ := gibbs_sum (K^2*a) (K^2*b) r
    (by linarith [hw.1]) (by linarith [hw'.1]) (by linarith)
  refine ⟨s, fun t ht => ?_⟩
  have he : (partition (K^2*a)-6)*(partition (K^2*b)-6) ≤ Z (K^2*a) (K^2*b) r t := by
    unfold Z
    exact (hs t ht).trans (sum_attach t (gibbs (K^2*a) (K^2*b) r)).symm.le
  have hz := (mul_pos h₀ h₀').trans_le he
  exact ⟨hz, lifted_A1 m R μ (discrete L hz) h₁, Law.noise_A2 _ _ _ _ hL hw hw' hr
    (discrete_noise μ m R P hz hw hw' hr he hR hP)⟩

end Cond292
