module

public import C3c.Cond292.TableBounds
public import C3c.Cond292.Parent

@[expose] public section

/-! Strict r3 rate with explicit room for finite coding losses and rounding. -/
noncomputable section
open Real
namespace Cond292.Mixed

def u : ℝ := -0.000013359166646507
def x : ℝ := 0.019347090633174416
def γ : ℝ := 1.821457291947134349
def c₁ : ℝ := 1.699226404943128
def a := 1 + u
def b := (1-u^2-x^2)/a
def r := -x/a
def covariance := model a b r
def ε : ℝ := 1/10^17
def e₀ := table.H D - table.H F

structure Bounds (n : ℕ) (P : Profile) : Prop where
  s : P.s ≤ n * table.H A
  t : P.t ≤ n * table.H B
  p : P.p ≤ n * (table.H W + e₀ + ε)
  q : P.q ≤ n * table.H Q
  d : n * (table.H D - ε) ≤ P.d
  j : n * (table.H J - ε) ≤ P.j

lemma noiseA :
    -66796279404844/10^19 ≤ covariance.scalar sRow ∧ covariance.scalar sRow ≤ -66796279404841/10^19 := by
  norm_num [covariance, model, a, b, r, u, x, Cov.scalar, Cov.quad, sRow]
  constructor <;> linarith only [sigmaA.1, sigmaA.2]

lemma noiseB :
    66795387068173/10^19 ≤ covariance.scalar tRow ∧ covariance.scalar tRow ≤ 66795387068176/10^19 := by
  norm_num [covariance, model, a, b, r, u, x, Cov.scalar, Cov.quad, tRow]
  constructor <;> linarith only [sigmaB.1, sigmaB.2]

lemma noiseW :
    3368052427274139554/10^19 ≤ covariance.scalar pRow ∧ covariance.scalar pRow ≤ 3368052427274139557/10^19 := by
  norm_num [covariance, model, a, b, r, u, x, Cov.scalar, Cov.quad, pRow]
  constructor <;> linarith only [sigmaW.1, sigmaW.2]

lemma noiseQ :
    3561547478388258384/10^19 ≤ covariance.scalar qRow ∧ covariance.scalar qRow ≤ 3561547478388258387/10^19 := by
  norm_num [covariance, model, a, b, r, u, x, Cov.scalar, Cov.quad, qRow]
  constructor <;> linarith only [sigmaQ.1, sigmaQ.2]

lemma noiseD :
    8124024604147701019/10^19 ≤ covariance.scalar dRow ∧ covariance.scalar dRow ≤ 8124024604147701022/10^19 := by
  norm_num [covariance, model, a, b, r, u, x, Cov.scalar, Cov.quad, dRow]
  constructor <;> linarith only [sigmaD.1, sigmaD.2]

lemma noiseJ :
    -1871900829725958/10^19 ≤ (1/2:ℝ)*log covariance.det ∧ (1/2:ℝ)*log covariance.det ≤ -1871900829725955/10^19 := by
  norm_num [covariance, model, a, b, r, u, x, Cov.det]
  constructor <;> linarith only [sigmaJ.1, sigmaJ.2]

variable {n L : ℕ} {P : Profile} (h : Bounds n P)
  (hn : 0 < (n:ℝ)) (hl : γ*n ≤ (L:ℝ)) (hh : (L:ℝ) ≤ (γ+ε)*n)

include h hn hl in
lemma density : P.s ≤ 0.38056 * L := by
  unfold γ at hl
  linarith only [h.s, hl, hn, mul_le_mul_of_nonneg_left HA.2 hn.le]

include h hn hl hh in
lemma inequalities :
    (ideal P L covariance).M ≤ 0.69315934848208330*n ∧
    2.21274084754211348*n ≤ (ideal P L covariance).d ∧
    0.73266776613101235*n ≤ (ideal P L covariance).j := by
  unfold γ at hl hh
  unfold ε at hh
  have hL : (0:ℝ) ≤ L := by positivity
  simp only [Profile.M, ideal, max_le_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
  · have ht := h.s
    linarith only [ht, hn, hl, hh, mul_le_mul_of_nonneg_left HA.2 hn.le,
      mul_le_mul_of_nonneg_left noiseA.2 hL]
  · have ht := h.t
    linarith only [ht, hn, hl, hh, mul_le_mul_of_nonneg_left HB.2 hn.le,
      mul_le_mul_of_nonneg_left noiseB.2 hL]
  · have ht := h.p
    unfold e₀ ε at ht
    linarith only [ht, hn, hl, hh, mul_le_mul_of_nonneg_left HW.2 hn.le,
      mul_le_mul_of_nonneg_left noiseW.2 hL,
      mul_le_mul_of_nonneg_left HD.2 hn.le, mul_le_mul_of_nonneg_left HF.1 hn.le]
  · have ht := h.q
    linarith only [ht, hn, hl, hh, mul_le_mul_of_nonneg_left HQ.2 hn.le,
      mul_le_mul_of_nonneg_left noiseQ.2 hL]
  · have ht := h.d
    unfold ε at ht
    linarith only [ht, hn, hl, hh, mul_le_mul_of_nonneg_left HD.1 hn.le,
      mul_le_mul_of_nonneg_left noiseD.1 hL]
  · have ht := h.j
    unfold ε at ht
    linarith only [ht, hn, hl, hh, mul_le_mul_of_nonneg_left HJ.1 hn.le,
      mul_le_mul_of_nonneg_left noiseJ.1 hL]

include h hn hl hh in
lemma rate (hj : P.j ≤ P.s + P.t) :
    let I := ideal P L covariance
    I.M < I.d ∧ I.j < 2*I.M ∧ c₁ < I.A := by
  intro I
  obtain ⟨hm,hd,hj'⟩ := inequalities h hn hl hh
  have hL : (0:ℝ) < L := by unfold γ at hl; linarith
  have hs : I.s ≤ I.M := le_trans (le_max_left _ _) (le_max_left _ _)
  have ht : I.t ≤ I.M := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk : I.j < 2*I.M := by
    have hv : 1/2*log covariance.det < covariance.scalar sRow + covariance.scalar tRow := by
      linarith only [noiseJ.2, noiseA.1, noiseB.1]
    change P.s + L*covariance.scalar sRow ≤ I.M at hs
    change P.t + L*covariance.scalar tRow ≤ I.M at ht
    change P.j + L*(1/2*log covariance.det) < 2*I.M
    linarith only [hs, ht, hj, mul_lt_mul_of_pos_left hv hL]
  have hD : I.M < I.d := by unfold I; linarith only [hm,hd,hn]
  refine ⟨hD,hk,?_⟩
  apply (lt_div_iff₀ (show 0 < I.M+I.d-I.j by linarith only [hD,hk])).mpr
  unfold I c₁
  linarith only [hm,hd,hj',hn]
