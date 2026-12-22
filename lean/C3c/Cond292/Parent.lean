module

public import C3c.Cond292.Approximation
public import C3c.Cond292.Realization
public import C3c.Cond292.ResidueDensity

@[expose] public section

/-! Coverage for every fixed residue profile meeting the density bound.
The order of choices is residue law, mesh, finite truncation, block length.
All entropy quantities, including the ideal profile, use nats. -/
noncomputable section
open Real Finset
namespace Cond292
variable {L : ℕ} {Ω : Type} [Fintype Ω]
  (μ : Law Ω) (m : Moduli L) (R P : Ω → Vec L)

lemma pair_profile {G Ψ : Type} [AddCommGroup G] [Fintype Ψ] (ν : Law Ψ) (X Y : Ω → G) :
    (μ.pair ν).profile (fun z => X z.1) (fun z => Y z.1) = μ.profile X Y := by
  have add : ((fun z : Ω × Ψ => X z.1) + fun z => Y z.1) =
      fun z => (X+Y) z.1 := rfl
  have sub : ((fun z : Ω × Ψ => X z.1) - fun z => Y z.1) =
      fun z => (X-Y) z.1 := rfl
  have target : ((fun z : Ω × Ψ => X z.1) - 2 • (fun z => Y z.1)) =
      fun z => (X-2 • Y) z.1 := by funext i; rfl
  unfold Law.profile
  rw [target, add, sub, μ.pair_H_left ν X, μ.pair_H_left ν Y,
    μ.pair_H_left ν (X+Y), μ.pair_H_left ν (X-Y), μ.pair_H_left ν (X-2 • Y),
    μ.pair_H_left ν (fun i => (X i,Y i))]

lemma residue_unchanged {s : Finset (ℤ × ℤ)} (ν : Law (Fin L → s)) :
    (μ.pair ν).resProfile m (lift m R Prod.fst) (lift m P Prod.snd) =
      μ.resProfile m R P := by
  let X := residue m ∘ R
  let Y := residue m ∘ P
  have hx : residue m ∘ lift (s := s) m R Prod.fst = fun z => X z.1 :=
    funext (lift_mod m R Prod.fst)
  have hy : residue m ∘ lift (s := s) m P Prod.snd = fun z => Y z.1 :=
    funext (lift_mod m P Prod.snd)
  rw [Law.resProfile, hx, hy]
  change (μ.pair ν).profile (fun z => X z.1) (fun z => Y z.1) = μ.profile X Y
  exact pair_profile μ ν X Y

/-- Simultaneous coverage property for a particular finite parent. -/
def Attains (c : ℝ) : Prop :=
  μ.A1 m R ∧ μ.A2 m R P ∧ (μ.profile R P).M < (μ.profile R P).d ∧
    c < (μ.profile R P).A ∧
    ∃ (p : ℕ) (δ : ℝ), Nat.Prime p ∧ 0 < δ ∧ ∀ N : ℕ, ∃ b : ℕ,
      N ≤ b ∧ 0 < b ∧ Hash.Realization R P μ b p δ 0.000004 c

/-- Every sufficiently wide and sufficiently well truncated discrete Gaussian works. -/
def Covered (a b r c : ℝ) : Prop :=
  ∃ K₀ : ℝ, ∀ K ≥ K₀, ∃ s : Finset (ℤ × ℤ), ∀ t ⊇ s,
    ∃ hz : 0 < Z (K^2*a) (K^2*b) r t,
    Attains (μ.pair (discrete L hz)) m (lift m R Prod.fst) (lift m P Prod.snd) c

theorem profile_coverage {a b r c : ℝ}
    (hL : 0 < L) (ha : 0 < a) (hb : 0 < b) (hr : |r| ≤ 1)
    (hR : Canonical m R) (hP : Canonical m P) (h₁ : μ.A1 m R)
    (hc : 1 < c) (hc' : c < 2)
    (hi : let I := ideal (μ.resProfile m R P) L (model a b r)
          I.M < I.d ∧ I.j < 2*I.M ∧ c < I.A) :
    Covered μ m R P a b r c := by
  let C := model a b r
  have hd : 0 < C.det := by rw [model_det]; positivity
  have hq : ∀ l ∈ rows, 0 < C.quad l := model_pos ha hb r
  obtain ⟨t,ht,ht',ht₁,ht₂⟩ := rate_tolerance _ L hL hi.1 hi.2.1 hi.2.2
  let e := t^2/12
  have he : 0 < e := by unfold e; positivity
  obtain ⟨A,hA⟩ := Large.eventual ha he
  obtain ⟨B,hB⟩ := Large.eventual hb he
  obtain ⟨W,hW⟩ := scale_width C hd ht he
  refine ⟨max W (max A B), fun K hK => ?_⟩
  simp only [max_le_iff] at hK
  have hₐ := hA K hK.2.1
  have hᵦ := hB K hK.2.2
  obtain ⟨hk,hw⟩ := hW K hK.1
  have h₀ : 0 < partition (K^2*a)-6 := by linarith [hₐ.wide.2]
  have h₀' : 0 < partition (K^2*b)-6 := by linarith [hᵦ.wide.2]
  obtain ⟨s,hs⟩ := gibbs_sum (K^2*a) (K^2*b) r
    (by linarith [hₐ.wide.1]) (by linarith [hᵦ.wide.1]) (by linarith)
  refine ⟨s,fun u hu => ?_⟩
  have hz' : (partition (K^2*a)-6)*(partition (K^2*b)-6) ≤ Z (K^2*a) (K^2*b) r u :=
    (hs u hu).trans (sum_attach u (gibbs (K^2*a) (K^2*b) r)).symm.le
  have hz := (mul_pos h₀ h₀').trans_le hz'
  let ν := μ.pair (discrete L hz)
  let U := lift (s := u) m R Prod.fst
  let V := lift (s := u) m P Prod.snd
  have noise := discrete_noise μ m R P hz hₐ.wide hᵦ.wide hr hz' hR hP
  have hn : ν.Near m U V (C.scale ((1+e)*K^2)) t := by
    rw [model_scale, mul_assoc, mul_assoc]
    exact ν.precision m U V hL he (by unfold e; linarith) hₐ hᵦ hr noise
  have hres : ν.resProfile m U V = μ.resProfile m R P :=
    residue_unchanged μ m R P (discrete L hz)
  have hg := ν.finite_rate m U V hL C hd hq ht ht' hk hw hn hc hc'
  rw [hres] at hg
  obtain ⟨hgt,hc₀⟩ := hg ht₁ ht₂
  exact ⟨hz, lifted_A1 m R μ (discrete L hz) h₁,
    ν.noise_A2 m U V hL hₐ.wide hᵦ.wide hr noise, hgt, hc₀,
    Hash.realize U V ν hL (by norm_num) (by linarith) hgt hc₀⟩

end Cond292
