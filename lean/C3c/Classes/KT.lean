module

public import C3c.Classes.Entropy
public import Mathlib.Tactic.Abel

/-! Weighted Katz–Tao inequality on finite abelian groups. -/

@[expose] public section

namespace C3c.Classes
open scoped Classical
variable {Ω G : Type} [Fintype Ω] [AddCommGroup G] [Fintype G] (μ : Law Ω)

lemma Law.cover {A B C D : Type} [Fintype A] [Fintype B]
    (X : Ω → A) (Y : Ω → B) (Z : Ω → C) (V : Ω → D)
    (hx : ∀ i j, X i = X j → Z i = Z j) (hy : ∀ i j, Y i = Y j → Z i = Z j)
    (hv : ∀ i j, X i = X j → Y i = Y j → V i = V j) :
    μ.H V + μ.H Z ≤ μ.H X + μ.H Y := by
  refine le_trans (add_le_add_left ?_ _) (μ.submod Z hx hy)
  apply μ.mono
  intro i j h
  exact hv i j (Prod.mk.inj h).1 (Prod.mk.inj h).2

lemma katzTao (S T : Ω → G) : 0 ≤ (profile μ S T).Δ := by
  let X := S - T
  let ν := μ.glue X
  let s := fun t : Law.Join X => S t.val.1
  let t := fun t : Law.Join X => T t.val.1
  let u := fun t : Law.Join X => S t.val.2
  let v := fun t : Law.Join X => T t.val.2
  let Z := fun i => s i + t i - v i
  let P := fun i => (s i, t i)
  let Q := fun i => (u i, v i)
  let B := fun i => (P i, Q i)
  have ex (i) : s i - t i = u i - v i := i.property
  have ez (i) : Z i = 2 • s i - u i := by
    unfold Z
    calc
      _ = 2 • s i - ((s i - t i) + v i) := by abel
      _ = _ := by rw [ex, sub_add_cancel]
  have ed (i) : u i - 2 • v i = Z i - 2 • t i := by
    unfold Z
    calc
      _ = u i - v i - v i := by abel
      _ = _ := by rw [← ex]; abel
  have h₁ := ν.cover (fun i => (s i, u i)) (fun i => (s i + t i, v i)) Z B
    (by
      intro i j h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      rw [ez, ez j, h₁, h₂])
    (by
      intro i j h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      simp only [Z, h₁, h₂])
    (by
      intro i j h k
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      obtain ⟨h₃, h₄⟩ := Prod.mk.inj k
      rw [h₁] at h₃
      simp only [B, P, Q, h₁, h₂, h₄, add_left_cancel h₃])
  have h₂ := ν.cover (fun i => (Z i, t i)) Q (fun i => u i - 2 • v i) B
    (by
      intro i j h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      rw [ed, ed j, h₁,h₂])
    (by
      intro i j h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      rw [h₁,h₂])
    (by
      intro i j h k
      obtain ⟨_, he⟩ := Prod.mk.inj h
      obtain ⟨hu,hv⟩ := Prod.mk.inj k
      have hs := ex i
      rw [he, hu, hv, ← ex j] at hs
      have hs' : s i = s j := by simpa using congrArg (· + t j) hs
      simp only [B, P, hs', he, k])
  have hB : ν.H B = μ.H (fun i => (S i, T i)) + μ.H (fun i => (S i, T i)) - μ.H X := by
    apply μ.glue_H X (X := fun i => (S i, T i)) (Y := fun i => (S i, T i)) <;>
      intro i j h <;> simp only [X, Pi.sub_apply, (Prod.mk.inj h).1, (Prod.mk.inj h).2]
  have hQ : ν.H Q = μ.H (fun i => (S i, T i)) := μ.glue_right X (fun i => (S i, T i))
  have hs : ν.H s = μ.H S := μ.glue_left X S
  have ht : ν.H t = μ.H T := μ.glue_left X T
  have hu : ν.H u = μ.H S := μ.glue_right X S
  have hv : ν.H v = μ.H T := μ.glue_right X T
  have hp : ν.H (fun i => s i + t i) = μ.H (S + T) := μ.glue_left X (S + T)
  have hd : ν.H (fun i => u i - 2 • v i) = μ.H (fun i => S i - 2 • T i) :=
    μ.glue_right X (fun i => S i - 2 • T i)
  simp only [Profile.Δ, profile]
  change 0 ≤ 2 * μ.H S + 2 * μ.H T + μ.H (S + T) + 2 * μ.H X - _ - _
  linarith only [h₁,h₂,hB,hQ,hs,ht,hu,hv,hp,hd,ν.subadd s u,
    ν.subadd (fun i => s i + t i) v, ν.subadd Z t]

end C3c.Classes
