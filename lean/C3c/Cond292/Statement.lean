module

public import C3c.Cond292.Merge
public import C3c.Cond292.Broad
public import C3c.Cond292.Instance
public import C3c.Cond292.FlipInstance
public import C3c.Cond292.Certified
public import C3c.Cond292.Cube

@[expose] public section

/-! Theorem 1.3(a). All entropies and losses here are in nats. -/
namespace Cond292

variable {Ω : Type} [Fintype Ω] {L : ℕ} (hL : 0 < L)
  (μ : Law Ω) (m : Moduli L) (S T : Ω → Vec L)

include hL

/-- (i) Theorem A, including the strict linear margin (3). -/
theorem theoremA (h₁ : μ.A1 m S) (h₂ : μ.A2 m S T) :
    (μ.profile S T).margin L ∧
    (μ.profile S T).d ≤ 292/171 * (μ.profile S T).M := by
  have h := μ.margin_of_A1_A2 hL m S T h₁ h₂
  exact ⟨h, plain_bound h (μ.target_le_joint S T)⟩

/-- (ii) Upper bound on the amplified rate of a parent. -/
theorem hashRate (h₁ : μ.A1 m S) (h₂ : μ.A2 m S T)
    (hd : (μ.profile S T).M < (μ.profile S T).d) :
    (μ.profile S T).A ≤ 292/171 := by
  exact rate_bound (μ.margin_of_A1_A2 hL m S T h₁ h₂) hd (μ.joint_le_twice S T)

/-- (iii) Theorem B. The child can be any finite pair law satisfying (9). -/
theorem theoremB {Ω' G : Type} [Fintype Ω'] [AddCommGroup G]
    (ν : Law Ω') (U V : Ω' → G) (b η : ℝ)
    (h₃ : (μ.profile S T).margin L) (hb : 0 < b)
    (_hη : 0 ≤ η) (hη' : η ≤ 0.000004)
    (h₉ : (μ.profile S T).transfer (ν.profile U V) L b η) :
    (ν.profile U V).d ≤ 292/171 * (ν.profile U V).M := by
  exact transfer_bound hL h₃ hb hη' h₉ (ν.target_le_joint U V)

end Cond292

namespace Cond292
open Mixed Mixed.Split

/-- (iv) Simultaneous realization at the r3 rate. The mod-2/4/5 projection
has the prescribed two row counts for n = k³. For every sufficiently wide
and well truncated Gaussian lift, arbitrarily long common hashes allow a
selection satisfying (9) and achieving the lower rate on the same edges. -/
theorem coverage (N : ℕ) :
    ∃ k : ℕ,
      let n := k^3
      let d := rowsTwo k
      let l := rowsFive k
      let L := ⌈γ*n⌉₊
      N ≤ n ∧ 0 < n ∧ d ≤ n ∧ n+l ≤ L ∧
      ∃ (v : Layout n (n-d) d) (h : Mat n (n-d) d l)
        (e : Fin L ≃ Index (n-d) d l (L-(n+l))),
        let m := modulus ∘ e
        let R := Split.repr e (Split.read v A h)
        let P := Split.repr e (Split.read v B h)
        (table.iid n).H (residue m ∘ R) ≤ 0.38056*L ∧
        ∃ K₀ : ℝ, ∀ K ≥ K₀, ∃ s : Finset (ℤ × ℤ), ∀ t ⊇ s,
          ∃ hz : 0 < Z (K^2*a) (K^2*b) r t,
            Certified ((table.iid n).pair (discrete L hz))
              (lift m R Prod.fst) (lift m P Prod.snd) m c₁ := by
  obtain ⟨k,hN,hn,h₂,hl,v,h,e,hd,K₀,hK⟩ := instance_exists N
  refine ⟨k,hN,hn,h₂,hl,v,h,e,hd,K₀,fun K hk => ?_⟩
  obtain ⟨s,hs⟩ := hK K hk
  refine ⟨s,fun t ht => ?_⟩
  obtain ⟨hz,hz'⟩ := hs t ht
  exact ⟨hz,certify _ _ _ (by omega) hz'⟩

end Cond292

namespace Cond292

/-- (iv), fixed-weight flip variant. There are arbitrarily large residue
blocks for the r1 rate, with one odd cyclic checksum and the same certified
wide-Gaussian and common-hash stages as in the mixed-modulus case. -/
theorem coverage_r1 (N : ℕ) :
    ∃ n k L M : ℕ, N ≤ n ∧ 0 < n ∧ k ≤ n ∧ n+1 ≤ L ∧
      (k:ℝ) = n*Flip.w ∧ (L:ℝ) = Flip.γ*n ∧ M = 2*n.choose k+1 ∧
      ∃ (hx : Nonempty (Flip.Mask n k)) (hm : NeZero M), @Flip.Achieves n k L M hx hm := by
  obtain ⟨n,k,L,hN,hn,hk,hL,he,hl,ho⟩ := Flip.sizes N
  let M := 2*n.choose k+1
  let hx : Nonempty (Flip.Mask n k) :=
    Fintype.card_pos_iff.mp (by rw [Flip.mask_card]; exact Nat.choose_pos hk)
  let hm : NeZero M := ⟨Nat.succ_ne_zero _⟩
  obtain ⟨h,hb⟩ := Flip.residue_exists (M := M) hk he ho (Flip.unit_two _) rfl
  exact ⟨n,k,L,M,hN,hn,hk,hL,he,hl,rfl,hx,hm,Flip.achieve hn hL hl h hb⟩

end Cond292
