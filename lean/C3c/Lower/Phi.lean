module

public import C3c.Lower.Defs

@[expose] public section

/-! L-Phi and the weighted comparison from D4. -/
namespace C3c.Lower

theorem phi_shift (M D J t : ℝ) : Φ (M-t) (D-t) (J-2*t) = Φ M D J := by
  unfold Φ
  congr 1 <;> ring

theorem phi_scale (M D J t : ℝ) (ht : t ≠ 0) :
    Φ (t*M) (t*D) (t*J) = Φ M D J := by
  unfold Φ
  rw [show 2*(t*D)-t*J = t*(2*D-J) by ring,
      show t*M+t*D-t*J = t*(M+D-J) by ring, mul_div_mul_left _ _ ht]

theorem phi_antitone_M {M M' D J : ℝ} (h : M ≤ M') (hd : 0 < M+D-J)
    (hn : 0 ≤ 2*D-J) : Φ M' D J ≤ Φ M D J :=
  div_le_div_of_nonneg_left hn hd (by linarith)

theorem phi_mono_D {M D D' J : ℝ} (h : D ≤ D') (hd : 0 < M+D-J)
    (hn : J ≤ 2*M) : Φ M D J ≤ Φ M D' J := by
  unfold Φ
  rw [div_le_div_iff₀ hd (by linarith : 0 < M+D'-J)]
  linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hn)]

theorem phi_mono_J {M D J J' : ℝ} (h : J ≤ J') (hd : 0 < M+D-J')
    (hn : M ≤ D) : Φ M D J ≤ Φ M D J' := by
  unfold Φ
  rw [div_le_div_iff₀ (by linarith : 0 < M+D-J) hd]
  linarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hn)]

theorem phi_continuousAt {p : Profile} (h : p.M+p.D-p.J ≠ 0) :
    ContinuousAt (fun t : ℝ × ℝ × ℝ => Φ t.1 t.2.1 t.2.2) (p.M,p.D,p.J) := by
  unfold Φ
  exact ((continuousAt_const.mul continuousAt_snd.fst).sub continuousAt_snd.snd).div
    ((continuousAt_fst.add continuousAt_snd.fst).sub continuousAt_snd.snd) h

theorem phi_le_iff {M D J r : ℝ} (hd : 0 < M+D-J) (hr : -1 < r) :
    Φ M D J ≤ (1+2*r)/(1+r) ↔ D + r*J ≤ (1+2*r)*M := by
  unfold Φ
  rw [div_le_div_iff₀ hd (by linarith : 0 < 1+r)]
  constructor <;> intro <;> linarith

end C3c.Lower
