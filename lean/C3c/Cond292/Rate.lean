module

public import C3c.Cond292.KT

@[expose] public section

/-! From the linear margin to the unamplified, amplified and transferred bounds. -/
namespace Cond292

lemma weighted_max (P : Profile) : weighted P.s P.t P.p P.q ≤ 5.84*P.M := by
  have h₁ : P.s ≤ P.M := le_max_of_le_left (le_max_left ..)
  have h₂ : P.t ≤ P.M := le_max_of_le_left (le_max_right ..)
  have h₃ : P.p ≤ P.M := le_max_of_le_right (le_max_left ..)
  have h₄ : P.q ≤ P.M := le_max_of_le_right (le_max_right ..)
  unfold weighted
  linarith

lemma margin_bound {P : Profile} {L : ℕ} (h : P.margin L) :
    P.d + 2.42*P.j ≤ 5.84*P.M - 0.000048*L :=
  by unfold Profile.margin at h; linarith [weighted_max P]

lemma plain_bound {P : Profile} {L : ℕ} (h : P.margin L) (hd : P.d ≤ P.j) :
    P.d ≤ 292/171 * P.M := by
  linarith only [margin_bound h, hd, Nat.cast_nonneg (α := ℝ) L]

lemma rate_bound {P : Profile} {L : ℕ} (h : P.margin L) (hd : P.M < P.d)
    (hj : P.j ≤ 2 * P.M) : P.A ≤ 292/171 := by
  have hpos : 0 < P.M + P.d - P.j := by linarith
  apply (div_le_iff₀ hpos).mpr
  linarith only [margin_bound h, Nat.cast_nonneg (α := ℝ) L]

lemma transfer_bound {P Q : Profile} {L : ℕ} {b η : ℝ}
    (hL : 0 < L) (h : P.margin L) (hb : 0 < b) (hη : η ≤ 0.000004)
    (h₉ : P.transfer Q L b η) (hd : Q.d ≤ Q.j) : Q.d ≤ 292/171 * Q.M := by
  have hm : 3.42*(P.j - 2*P.k + η*L) < 5.84*(P.M - P.k - η*L) := by
    unfold Profile.k
    linarith only [margin_bound h, mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg (α := ℝ) L),
      (by exact_mod_cast hL : (0:ℝ) < L)]
  linarith only [h₉.1, h₉.2, hd, mul_lt_mul_of_pos_left hm hb]

namespace Law
variable {Ω G : Type} [Fintype Ω] [AddCommGroup G] (μ : Law Ω) (S T : Ω → G)

lemma joint_le_twice : (μ.profile S T).j ≤ 2*(μ.profile S T).M := by
  let P := μ.profile S T
  have h₁ : P.s ≤ P.M := le_max_of_le_left (le_max_left ..)
  have h₂ : P.t ≤ P.M := le_max_of_le_left (le_max_right ..)
  have h₃ : P.j ≤ P.s + P.t := μ.joint_le S T
  change P.j ≤ 2 * P.M
  linarith

end Law
end Cond292
