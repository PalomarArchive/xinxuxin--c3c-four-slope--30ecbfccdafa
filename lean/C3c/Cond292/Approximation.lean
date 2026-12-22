module

public import C3c.Cond292.Profile

@[expose] public section

/-! A strict rate for the residue-plus-Gaussian profile persists at finite scale. -/
noncomputable section
open Real Finset
namespace Cond292.Law

variable {Ω : Type} [Fintype Ω] {L : ℕ} (μ : Law Ω) (m : Moduli L) (S T : Ω → Vec L)
  (hL : 0 < L) (C : Cov) (hd : 0 < C.det) (hq : ∀ l ∈ rows, 0 < C.quad l)
  {t k : ℝ} (ht : 0 < t) (ht' : t ≤ 1/4) (hk : 0 < k)
  (hw : ∀ l ∈ rows, (C.scale k).quad l / (C.scale k).det ≤ t)
  (hn : μ.Near m S T (C.scale k) t)

include hL hd hq ht ht' hk hn

lemma test_approx (l : Row) (hl : l ∈ rows) (hl' : 1 ≤ (l.1:ℝ)^2+(l.2:ℝ)^2) :
    μ.quotient m S T l ≤ L*(C.scalar l + shift k) + L*(3*t) := by
  have hd' : 0 < (C.scale k).det := by rw [Cov.scale_det]; positivity
  have hr' : 0 < (C.scale k).quad l := by rw [Cov.scale_quad]; exact mul_pos hk (hq l hl)
  have h₁ := (μ.stable m S T hL hd' ht ht' hn l hl' hr').1
  rw [C.scale_g hk (hq l hl), abs_le] at h₁
  apply le_trans (μ.quotient_bound hL m S T l hl')
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [h₁.2,ht]) (Nat.cast_nonneg _)

lemma max_approx :
    (μ.profile S T).M ≤ (ideal (μ.resProfile m S T) L C).M + L*shift k + L*(3*t) := by
  let I := ideal (μ.resProfile m S T) L C
  obtain ⟨hs,ht₀,hp,hq₀,_⟩ := μ.chains m S T
  have aux := μ.test_approx m S T hL C hd hq ht ht' hk hn
  let v := (L:ℝ)*shift k + L*(3*t)
  have h₁ : (μ.profile S T).s ≤ I.s + v := by
    dsimp only [I,ideal,v]
    linarith only [hs, aux sRow (by simp [rows]) (by norm_num [sRow])]
  have h₂ : (μ.profile S T).t ≤ I.t + v := by
    dsimp only [I,ideal,v]
    linarith only [ht₀, aux tRow (by simp [rows]) (by norm_num [tRow])]
  have h₃ : (μ.profile S T).p ≤ I.p + v := by
    dsimp only [I,ideal,v]
    linarith only [hp, aux pRow (by simp [rows]) (by norm_num [pRow])]
  have h₄ : (μ.profile S T).q ≤ I.q + v := by
    dsimp only [I,ideal,v]
    linarith only [hq₀, aux qRow (by simp [rows]) (by norm_num [qRow])]
  rw [add_assoc]
  apply max_le
  · exact max_le (h₁.trans (add_le_add_left (le_max_of_le_left (le_max_left ..)) _))
      (h₂.trans (add_le_add_left (le_max_of_le_left (le_max_right ..)) _))
  · exact max_le (h₃.trans (add_le_add_left (le_max_of_le_right (le_max_left ..)) _))
      (h₄.trans (add_le_add_left (le_max_of_le_right (le_max_right ..)) _))

lemma joint_approx :
    (ideal (μ.resProfile m S T) L C).j + 2*(L*shift k) - L*(3*t) ≤ (μ.profile S T).j := by
  have hd' : 0 < (C.scale k).det := by rw [Cov.scale_det]; positivity
  have hq' := hq sRow (by simp [rows])
  have hr' : 0 < (C.scale k).quad sRow := by rw [Cov.scale_quad]; exact mul_pos hk hq'
  have h₁ := (μ.stable m S T hL hd' ht ht' hn sRow (by norm_num [sRow]) hr').2.2.1
  rw [C.scale_gJ hk hd, quotientJ] at h₁
  dsimp only [ideal]
  linarith only [h₁]

include hw

lemma target_approx :
    (ideal (μ.resProfile m S T) L C).d + L*shift k - L*(3*t) ≤ (μ.profile S T).d := by
  have hd' : 0 < (C.scale k).det := by rw [Cov.scale_det]; positivity
  have hq' := hq dRow (by simp [rows])
  have hr' : 0 < (C.scale k).quad dRow := by rw [Cov.scale_quad]; exact mul_pos hk hq'
  have hi (i j : Ω) (h₁ : readout S T dRow i = readout S T dRow j)
      (h₂ : readout S T tRow i = readout S T tRow j) : (S i,T i) = (S j,T j) := by
    simp [readout,tRow] at h₂
    simp [readout,dRow,h₂] at h₁
    exact Prod.ext h₁ h₂
  have h := μ.row_close m S T hL hd' ht ht' hn dRow tRow
    (by norm_num [dRow]) (by norm_num [dRow,tRow]) hi hr' (hw dRow (by simp [rows]))
  rw [C.scale_g hk hq', (μ.chains m S T).2.2.2.2, abs_le] at h
  dsimp only [ideal]
  linarith only [h.1]

theorem finite_rate {c : ℝ} (hc : 1 < c) (hc' : c < 2)
    (h₁ : let P := ideal (μ.resProfile m S T) L C
          6*L*t < P.d-P.M)
    (h₂ : let P := ideal (μ.resProfile m S T) L C
          9*L*t < (2-c)*P.d+(c-1)*P.j-c*P.M) :
    (μ.profile S T).M < (μ.profile S T).d ∧ c < (μ.profile S T).A := by
  have hl : 0 < (L:ℝ) := by exact_mod_cast hL
  dsimp only at h₁ h₂
  exact rate_transfer (ideal (μ.resProfile m S T) L C) (μ.profile S T) c (L*shift k)
    (L*(3*t)) hc hc' (by positivity) (by linarith only [h₁]) (by linarith only [h₂])
    (μ.max_approx m S T hL C hd hq ht ht' hk hn)
    (μ.target_approx m S T hL C hd hq ht ht' hk hw hn)
    (μ.joint_approx m S T hL C hd hq ht ht' hk hn) (μ.joint_le_twice S T)

end Cond292.Law
