module

public import C3c.Classes.Cells

/-! Restriction rates under eventual count properties. The inequalities hold
for any sequence of cells obeying those properties, including deterministic
choices. No statement about the probability of sampling such cells is needed. -/

@[expose] public section

noncomputable section
namespace C3c.Classes
open Filter Topology Real

/-- The comparison in a form invariant under the common entropy translation. -/
def supportsRate (P : Profile) (C : ℝ) :=
  (2-C)*P.D + (C-1)*P.J ≤ C*P.M

lemma support_at_rate {P : Profile} (hd : P.M < P.D) (hj : P.J < 2*P.M) :
    supportsRate P P.rate ∧ 1 ≤ P.rate ∧ P.rate ≤ 2 := by
  have h : 0 < P.M + P.D - P.J := by linarith
  simp only [supportsRate, Profile.rate, Φ]
  refine ⟨?_, (le_div_iff₀ h).mpr (by linarith), (div_le_iff₀ h).mpr (by linarith)⟩
  apply le_of_eq
  field_simp
  ring

/-- Interpolation of the two target bounds cancels the hash length b. -/
lemma interpolate {P : Profile} {b C R D η : ℝ} (hC : supportsRate P C)
    (h₁ : 1 ≤ C) (h₂ : C ≤ 2) (he : 0 ≤ η)
    (hr : P.J - 2*b - 2*η ≤ R) (hr' : 0 ≤ R) (hd : D ≤ R) (ht : D ≤ P.D-b+η) :
    D ≤ C * (R - (max (P.J-P.M-b) 0 + η)) + 6*η := by
  unfold supportsRate at hC
  rcases le_total 0 (P.J-P.M-b) with h|h
  · rw [max_eq_left h]
    linarith only [hC, hr, mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr h₁),
      mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr h₂), he]
  · rw [max_eq_right h]
    linarith only [hd, mul_le_mul_of_nonneg_right h₁ hr', mul_le_mul_of_nonneg_right h₂ he, he]

lemma Cell.estimate (c : Cell) {P : Profile} {b C η : ℝ}
    (hC : supportsRate P C) (h₁ : 1 ≤ C) (h₂ : C ≤ 2) (he : 0 < η) (he' : η ≤ 1)
    (hc : c.Counts P b η) (hn : -log₂ η ≤ (c.n:ℝ)*(η/8))
    (hm : c.uniform.H c.X ≤ c.M) (hm' : 0 < c.test) :
    (1-η) * c.out ≤ C * c.test + 6*η := by
  obtain ⟨hr, ht, hb, hq⟩ := hc
  have hd := c.output_target.trans ht
  have hC' : 0 ≤ C := by linarith
  rcases le_total 0 (P.D-b) with h|h
  · rw [max_eq_left h] at hd
    have hR : 0 ≤ c.R := by
      apply div_nonneg _ (by positivity)
      exact div_nonneg (log_nonneg (by exact_mod_cast (show 1 ≤ c.q from c.hq)))
        (log_nonneg (by norm_num))
    have hu := interpolate hC h₁ h₂ he.le (b := b) (by linarith only [hr,hq,he])
      hR c.output_joint hd
    have hbad := c.exceptional (a := max (P.J-P.M-b) 0 + η) he hn (by
      intro hp
      linarith only [hb hp,hq])
    have hl := c.test_lower hm he' hbad
    linarith only [mul_le_mul_of_nonneg_left hl hC',
      mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr he'),sq_nonneg η]
  · rw [max_eq_right h] at hd
    linarith only [mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr he'), sq_nonneg η,
      mul_nonneg hC' hm'.le, he]

/-- A type limit uses a diverging sequence of block lengths, with positive
lower test rate and the three cell bounds at every fixed tolerance. -/
def TypeRate (P : Profile) (r : ℝ) :=
  ∃ (c : ℕ → Cell) (b δ : ℝ), 0 ≤ b ∧ 0 < δ ∧
    Tendsto (fun i => ((c i).n : ℝ)) atTop atTop ∧
    (∀ᶠ i in atTop, (c i).uniform.H (c i).X ≤ (c i).M ∧ δ ≤ (c i).test) ∧
    (∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, (c i).Counts P b η) ∧
    Tendsto (fun i => (c i).out / (c i).test) atTop (𝓝 r)

lemma TypeRate.le {P : Profile} {r C : ℝ} (h : TypeRate P r)
    (hC : supportsRate P C) (h₁ : 1 ≤ C) (h₂ : C ≤ 2) : r ≤ C := by
  obtain ⟨c,b,δ,_,hδ,hn,hm,hc,hr⟩ := h
  have aux (η : ℝ) (he : 0 < η) (he' : η ≤ 1) : (1-η)*r ≤ C + 6*η/δ := by
    apply le_of_tendsto (hr.const_mul (1-η))
    filter_upwards [hm, hc η he, (hn.atTop_mul_const (by positivity : 0 < η/8)).eventually
      (eventually_ge_atTop (-log₂ η))] with i hi hi' hl
    have ht := lt_of_lt_of_le hδ hi.2
    have hu := (c i).estimate hC h₁ h₂ he he' hi' hl hi.1 ht
    rw [← mul_div_assoc]
    refine le_trans ((div_le_iff₀ ht).mpr (show _ ≤ (C+6*η/(c i).test)*(c i).test by
      rw [add_mul, div_mul_cancel₀ _ ht.ne']; exact hu)) ?_
    exact add_le_add_right (div_le_div_of_nonneg_left (by positivity) hδ hi.2) _
  have hid : Tendsto (fun η : ℝ => η) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have l : Tendsto (fun η : ℝ => (1-η)*r) (𝓝[>] 0) (𝓝 ((1-0)*r)) :=
    (tendsto_const_nhds.sub hid).mul_const r
  have u : Tendsto (fun η : ℝ => C+6*η/δ) (𝓝[>] 0) (𝓝 (C+6*0/δ)) :=
    tendsto_const_nhds.add ((hid.const_mul 6).div_const δ)
  suffices (1-0)*r ≤ C+6*0/δ by simpa using this
  apply le_of_tendsto_of_tendsto l u
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (ge_mem_nhds (by norm_num : (0:ℝ) < 1))] with η he he'
  exact aux η he he'

lemma TypeRate.parent {P : Profile} {r : ℝ} (h : TypeRate P r)
    (hd : P.M < P.D) (hj : P.J < 2*P.M) : r ≤ P.rate :=
  let hs := support_at_rate hd hj
  h.le hs.1 hs.2.1 hs.2.2

end C3c.Classes
