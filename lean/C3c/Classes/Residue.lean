module

public import C3c.Classes.KT
public import C3c.Classes.Certificates

/-! Residue estimates. We keep the combinations J - h_s - w and J - h_t - w
intact. They are the two defects minus the corresponding mutual informations. -/

@[expose] public section

noncomputable section
namespace C3c.Classes
open Real

variable {Ω G : Type} [Fintype Ω] [AddCommGroup G] [Fintype G]
  (μ : Law Ω) (S T : Ω → G) {n : ℕ} (φ : G →+ Bits n)

def mask (i : Ω) := φ (S i - T i)

omit [Fintype Ω] [Fintype G] in
lemma mask_plus (i : Ω) : mask S T φ i = φ ((S+T) i) := by
  have e : ∀ x : ZMod 2, -x = x := by decide
  simp only [mask, Pi.add_apply, map_add, map_neg, sub_eq_add_neg]
  ext j
  rw [Pi.add_apply, Pi.neg_apply, e, Pi.add_apply]

lemma diagonal_bound :
    let P := profile μ S T
    P.D + P.J + μ.H (mask S T φ) ≤ P.s + P.t + P.plus + P.minus := by
  let R := fun i => 2 • T i
  let Y := fun i => ((S+T) i, (S-T) i)
  have e (i) : R i = (S+T) i - (S-T) i := by simp only [R, Pi.add_apply, Pi.sub_apply]; abel
  have h₁ := μ.submod (mask S T φ) (X := S+T) (Y := S-T)
    (by intro i j h; rw [mask_plus, mask_plus, h])
    (by intro i j h; exact congrArg φ h)
  have h₂ := μ.cover T Y R (fun i => (S i, T i))
    (by intro i j h; simp only [R,h])
    (by
      intro i j h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      rw [e, e j, h₁,h₂])
    (by
      intro i j ht hy
      have hp : S i + T i = S j + T j := (Prod.mk.inj hy).1
      rw [ht] at hp
      rw [ht, add_right_cancel hp])
  have h₃ : μ.H (fun i => S i - 2 • T i) ≤ μ.H S + μ.H R := by
    refine le_trans (μ.mono ?_) (μ.subadd S R)
    intro i j h
    exact congrArg (fun p : G × G => p.1 - p.2) h
  dsimp only [profile]
  change μ.H Y + _ ≤ _ at h₁
  linarith only [h₁,h₂,h₃]

lemma defect_bound {m : ℕ} {η : ℝ} (h : Bin μ S T η m) :
    ∃ (n : ℕ) (φ : G →+ Bits n),
      let P := profile μ S T
      P.J - P.s - μ.H (mask S T φ) ≤ η*m ∧ P.J - P.t - μ.H (mask S T φ) ≤ η*m := by
  obtain ⟨n,ψ,hs,ht⟩ := h
  let W := mask S T ψ
  refine ⟨n,ψ,?_⟩
  have es : μ.H (fun i => (S i, (T i, W i))) = μ.H (fun i => (S i,T i)) := by
    apply μ.equiv
    intro i j
    simp only [Prod.mk.injEq,W,mask]
    grind
  have et : μ.H (fun i => (T i, (S i, W i))) = μ.H (fun i => (S i,T i)) := by
    apply μ.equiv
    intro i j
    simp only [Prod.mk.injEq,W,mask]
    grind
  change μ.cond S (fun i => (T i,W i)) ≤ _ at hs
  change μ.cond T (fun i => (S i,W i)) ≤ _ at ht
  unfold Law.cond at hs ht
  rw [es] at hs
  rw [et] at ht
  change μ.H (fun i => (S i,T i)) - μ.H S - μ.H W ≤ _ ∧
    μ.H (fun i => (S i,T i)) - μ.H T - μ.H W ≤ _
  constructor <;> linarith only [hs, ht, μ.subadd S W, μ.subadd T W]

lemma binary_residue {m : ℕ} (h : Bin μ S T (1/50000) m) :
    binary.L (profile μ S T) ≤ (3-binary.r)/50000 * m := by
  obtain ⟨n,ψ,hs,ht⟩ := defect_bound μ S T h
  have h₁ := diagonal_bound μ S T ψ
  have h₂ := katzTao μ S T
  unfold Profile.Δ at h₂
  norm_num [Weights.L, binary, row]
  linarith only [h₁,h₂,hs,ht]

lemma excess_identity (P : Profile) :
    excess.L P = (1-excess.r/3)*P.E - excess.r/3*P.Δ := by
  simp only [Weights.L, excess, Profile.Δ, Profile.E]
  ring

lemma excess_residue {m : ℕ} (h : Exc μ S T 2 m) :
    excess.L (profile μ S T) ≤ (1-excess.r/3)*2 * m := by
  rw [excess_identity]
  unfold Exc at h
  norm_num [excess]
  linarith only [h,katzTao μ S T]

end C3c.Classes
