module

public import C3c.Cond292.Weight
public import C3c.Cond292.Parent

@[expose] public section

/-! The fixed-weight flip rate. All scale parameters are rational, and the
finite-block overhead below includes the single cyclic checksum. -/
noncomputable section
open Real
namespace Cond292.Flip
open Mixed (two)

def γ : ℝ := 1.82171505979
def x : ℝ := 0.019317034619
def c : ℝ := 1.6992261807052765
def cov := model 1 (1-x^2) (-x)

lemma entropy_bounds :
    0.03977804061890128086 ≤ entropy ∧ entropy ≤ 0.03977804061890128088 := by
  norm_num [entropy,w]
  constructor <;> linarith only [log_flip.1,log_flip.2,log_stay.1,log_stay.2]

lemma scalar_s : cov.scalar sRow = 0 := by
  norm_num [Cov.scalar,Cov.quad,cov,model,sRow,x]

lemma scalar_t : cov.scalar tRow = 0 := by
  norm_num [Cov.scalar,Cov.quad,cov,model,tRow,x]

lemma plus : γ*cov.scalar pRow ≤ 0.693147180559945310 - 2*entropy - 1/10^19 := by
  norm_num [γ,Cov.scalar,Cov.quad,cov,model,pRow,x]
  linarith only [log_plus.2,entropy_bounds.2]

lemma minus : γ*cov.scalar qRow ≤ 0.693147180559945310 - entropy - w*log 2 := by
  norm_num [γ,Cov.scalar,Cov.quad,cov,model,qRow,x,w]
  linarith only [log_minus.2,entropy_bounds.2,two.2]

lemma target_lower :
    2.212862260419693671 ≤ log 2 + entropy - 1/10^19 + γ*cov.scalar dRow := by
  norm_num [γ,Cov.scalar,Cov.quad,cov,model,dRow,x]
  linarith only [log_target.1,entropy_bounds.1,two.1]

lemma joint_lower : log cov.det < 0 ∧
    0.732585273241978816 ≤ log 2 + entropy - 1/10^19 + γ*(1/2*log cov.det) := by
  norm_num [γ,Cov.det,cov,model,x]
  constructor <;> linarith only [log_joint.1,log_joint.2,entropy_bounds.1,two.1]

structure Bounds (n : ℕ) (P : Profile) : Prop where
  s : P.s ≤ n*log 2
  t : P.t ≤ n*log 2
  p : P.p ≤ n*(2*entropy+1/10^19)
  q : P.q ≤ n*(entropy+w*log 2)
  d : n*(log 2+entropy-1/10^19) ≤ P.d
  j : P.d ≤ P.j
  sub : P.j ≤ P.s+P.t

lemma rate {P : Profile} {n L : ℕ} (hn : 0 < (n:ℝ)) (hl : (L:ℝ) = γ*n)
    (h : Bounds n P) :
    let I := ideal P L cov
    P.s ≤ 0.38056*L ∧ I.M < I.d ∧ I.j < 2*I.M ∧ c < I.A := by
  intro I
  have hL : 0 < (L:ℝ) := by rw [hl,γ]; positivity
  have h₀ : P.s ≤ 0.38056*L := by
    unfold γ at hl
    linarith only [hl,h.s,hn,mul_le_mul_of_nonneg_left two.2 hn.le]
  have hm : I.M ≤ 0.693147180559945310*n := by
    simp only [I,ideal,Profile.M,scalar_s,scalar_t,max_le_iff,hl]
    refine ⟨⟨?_,?_⟩,?_,?_⟩
    · linarith only [h.s,hn,mul_le_mul_of_nonneg_left two.2 hn.le]
    · linarith only [h.t,hn,mul_le_mul_of_nonneg_left two.2 hn.le]
    · linarith only [h.p,mul_le_mul_of_nonneg_left plus hn.le]
    · linarith only [h.q,mul_le_mul_of_nonneg_left minus hn.le]
  have hd : 2.212862260419693671*n ≤ I.d := by
    simp only [I,ideal,hl]
    linarith only [h.d,mul_le_mul_of_nonneg_left target_lower hn.le]
  have hj : 0.732585273241978816*n ≤ I.j := by
    simp only [I,ideal,hl]
    linarith only [h.d,h.j,mul_le_mul_of_nonneg_left joint_lower.2 hn.le]
  have hs : P.s ≤ I.M := by
    have hx : I.s ≤ I.M := le_trans (le_max_left _ _) (le_max_left _ _)
    simpa only [I,ideal,scalar_s,mul_zero,add_zero] using hx
  have ht : P.t ≤ I.M := by
    have hx : I.t ≤ I.M := le_trans (le_max_right _ _) (le_max_left _ _)
    simpa only [I,ideal,scalar_t,mul_zero,add_zero] using hx
  have hk : I.j < 2*I.M := by
    change P.j + L*(1/2*log cov.det) < _
    linarith only [hs,ht,h.sub,mul_neg_of_pos_of_neg hL joint_lower.1]
  have he : I.M < I.d := by linarith only [hm,hd,hn]
  refine ⟨h₀,he,hk,?_⟩
  apply (lt_div_iff₀ (show 0 < I.M+I.d-I.j by linarith only [he,hk])).mpr
  unfold c
  linarith only [hm,hd,hj,hn]

end Cond292.Flip
