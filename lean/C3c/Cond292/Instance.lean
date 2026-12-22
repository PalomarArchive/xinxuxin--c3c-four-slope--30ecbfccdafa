module

public import C3c.Cond292.Heights
public import C3c.Cond292.Padding

@[expose] public section

/-! Realize the certified r3 profile using sufficiently many independent digits. -/
noncomputable section
open Real
namespace Cond292.Mixed.Split

variable {n : ℕ}

def Achieves (n d l L : ℕ) : Prop :=
  ∃ (v : Layout n (n-d) d) (h : Mat n (n-d) d l) (e : Fin L ≃ Index (n-d) d l (L-(n+l))),
    let m := modulus ∘ e
    let R := repr e (read v A h)
    let P := repr e (read v B h)
    (table.iid n).H (residue m ∘ R) ≤ 0.38056*L ∧
      Covered (table.iid n) m R P a b r c₁

lemma achieve {d l L : ℕ} (hn : Long n) (hd : d ≤ n) (hsize : n+l ≤ L)
    (hl : γ*n ≤ (L:ℝ)) (hh : (L:ℝ) ≤ (γ+ε)*n)
    (v : Layout n (n-d) d) (h : Mat n (n-d) d l) (hp : Bounds n ((table.iid n).profile (read v A h) (read v B h))) :
    Achieves n d l L := by
  let e : Fin L ≃ Index (n-d) d l (L-(n+l)) := Fintype.equivOfCardEq (by
    simp only [Index,Fintype.card_sum,Fintype.card_fin]
    omega)
  let m := modulus ∘ e
  let R := repr e (read v A h)
  let P := repr e (read v B h)
  let μ := table.iid n
  have hB : Bounds n (μ.resProfile m R P) := by
    unfold m R P
    rw [repr, repr, Embedding.pad_profile _ (pad_injective e)]
    exact hp
  have hd := density hB hn.pos hl
  have hj : (μ.resProfile m R P).j ≤ (μ.resProfile m R P).s + (μ.resProfile m R P).t :=
    μ.joint_le _ _
  have hL : 0 < L := by
    have : 0 < n := by exact_mod_cast hn.pos
    omega
  refine ⟨v,h,e,hd,profile_coverage μ m R P hL ?_ ?_ ?_
    (Embedding.canonical_repr _ _) (Embedding.canonical_repr _ _) ?_ ?_ ?_ (rate hB hn.pos hl hh hj)⟩
  · norm_num [a,u]
  · norm_num [b,a,u,x]
  · norm_num [r,a,u,x,abs_le]
  · change (μ.resProfile m R P).s ≤ _
    linarith only [hd, Nat.cast_nonneg (α := ℝ) L]
  · norm_num [c₁]
  · norm_num [c₁]

theorem instance_exists (N : ℕ) :
    ∃ k : ℕ, N ≤ k^3 ∧ 0 < k^3 ∧ rowsTwo k ≤ k^3 ∧ k^3 + rowsFive k ≤ ⌈γ*(↑(k^3) : ℝ)⌉₊ ∧
      Achieves (k^3) (rowsTwo k) (rowsFive k) ⌈γ*(↑(k^3) : ℝ)⌉₊ := by
  obtain ⟨k,hN,hn,ht⟩ := long_exists N
  obtain ⟨hr,hl,hr',hd,hL⟩ := heights hn ht
  let v : Layout (k^3) (k^3 - rowsTwo k) (rowsTwo k) := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum,Fintype.card_fin]
    omega)
  obtain ⟨h,hp⟩ := matrix_exists v hn hr hl hr'
  refine ⟨k,hN,by exact_mod_cast hn.pos,hd,hL,achieve hn hd hL (Nat.le_ceil _) ?_ v h hp⟩
  have hx := Nat.ceil_lt_add_one (mul_pos (show 0 < γ by norm_num [γ]) hn.pos).le
  have ho := hn.overhead
  unfold δ at ho
  linarith only [hx,ho]

end Cond292.Mixed.Split
