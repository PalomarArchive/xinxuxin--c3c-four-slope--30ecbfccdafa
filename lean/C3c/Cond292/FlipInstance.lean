module

public import C3c.Cond292.FlipRate
public import C3c.Cond292.FlipPad
public import C3c.Cond292.Certified

@[expose] public section

/-! An explicit choice of r1 block sizes and a cyclic checksum of size
twice the number of masks plus one. -/
noncomputable section
open Real
namespace Cond292.Flip

lemma sizes (N : ℕ) :
    ∃ n k L : ℕ, N ≤ n ∧ 0 < n ∧ k ≤ n ∧ n+1 ≤ L ∧ (k:ℝ) = n*w ∧
      (L:ℝ) = γ*n ∧ log (n+1:ℝ)+3 ≤ (n:ℝ)/10^19 := by
  let n := 10^30 * (N+1)
  let k := 66126356 * 10^20 * (N+1)
  let L := 182171505979 * 10^19 * (N+1)
  refine ⟨n,k,L,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold n; omega
  · unfold n; positivity
  · unfold n k; omega
  · unfold n L; omega
  · unfold k n w; push_cast; ring
  · unfold L n γ; push_cast; ring
  · have hs : log (n+1:ℝ) ≤ log ((10:ℝ)^31 * (N+1:ℝ)) := by
      apply log_le_log (by positivity)
      unfold n; push_cast
      linarith only [Nat.cast_nonneg (α := ℝ) N]
    rw [log_mul (by positivity) (by positivity),log_pow] at hs
    norm_num at hs
    unfold n at hs ⊢
    push_cast at hs ⊢
    linarith only [hs,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10),
      log_le_sub_one_of_pos (by positivity : (0:ℝ) < N+1), Nat.cast_nonneg (α := ℝ) N]

variable {n k L M : ℕ}

lemma unit_two (N : ℕ) : ∃ u : ZMod (2*N+1), 2*u = 1 := by
  refine ⟨-(N : ZMod (2*N+1)),?_⟩
  have h := ZMod.natCast_self (2*N+1)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] at h
  rw [mul_neg,eq_neg_of_add_eq_zero_left h,neg_neg]

lemma residue_exists [Nonempty (Mask n k)] [NeZero M]
    (hk : k ≤ n) (he : (k:ℝ) = n*w) (hn : log (n+1:ℝ)+3 ≤ (n:ℝ)/10^19)
    (hu : ∃ u : ZMod M, 2*u = 1) (hm : M = 2*n.choose k+1) :
    ∃ h : Key n M, Bounds n ((Hash.flat (Sample n k)).profile (left h) (right h)) := by
  let μ := Hash.flat (Sample n k)
  obtain ⟨h,hd⟩ := key_exists (n := n) (k := k) hu (by omega)
  obtain ⟨hs,ht,hp,hq⟩ := test_bounds μ h
  obtain ⟨h₁,h₂⟩ := choose_bounds hk he
  have hc := Nat.choose_pos hk
  have hs' : log M ≤ 2 + log (n.choose k) := by
    have hl : log M ≤ log (3*(n.choose k:ℝ)) := by
      apply log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M)))
      exact_mod_cast (show M ≤ 3*n.choose k by omega)
    rw [log_mul (by norm_num) (by positivity)] at hl
    linarith only [hl,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  refine ⟨h,hs,ht,hp.trans ?_,hq.trans ?_,?_,μ.target_le_joint _ _,μ.joint_le _ _⟩
  · linarith only [h₂,hs',hn,log_nonneg (show (1:ℝ) ≤ n+1 by simp)]
  · rw [he]
    linarith only [h₂]
  · change _ ≤ μ.H (left h - 2 • right h)
    rw [target_eq]
    unfold μ
    linarith only [hd,h₁,hn,Mixed.two.2]

def Achieves (n k L M : ℕ) [Nonempty (Mask n k)] [NeZero M] : Prop :=
  ∃ (h : Key n M) (e : Fin L ≃ Index n (L-(n+1))),
    let m := modulus M ∘ e
    let R := Embedding.repr (pad M e) (left (k := k) h)
    let P := Embedding.repr (pad M e) (right (k := k) h)
    let μ := Hash.flat (Sample n k)
    μ.H (residue m ∘ R) ≤ 0.38056*L ∧
    ∃ K₀ : ℝ, ∀ K ≥ K₀, ∃ s : Finset (ℤ × ℤ), ∀ t ⊇ s,
      ∃ hz : 0 < Z (K^2*1) (K^2*(1-x^2)) (-x) t,
        Certified (μ.pair (discrete L hz)) (lift m R Prod.fst) (lift m P Prod.snd) m c

lemma achieve [Nonempty (Mask n k)] [NeZero M]
    (hn : 0 < n) (hL : n+1 ≤ L) (hl : (L:ℝ) = γ*n)
    (h : Key n M) (hb : Bounds n ((Hash.flat (Sample n k)).profile (left h) (right h))) :
    Achieves n k L M := by
  let e : Fin L ≃ Index n (L-(n+1)) := Fintype.equivOfCardEq (by
    simp only [Index,Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
    omega)
  let m := modulus M ∘ e
  let R := Embedding.repr (pad M e) (left (k := k) h)
  let P := Embedding.repr (pad M e) (right (k := k) h)
  let μ := Hash.flat (Sample n k)
  have hp : Bounds n (μ.resProfile m R P) := by
    unfold m R P
    rw [Embedding.pad_profile _ (pad_injective M e)]
    exact hb
  obtain ⟨hd,hi⟩ := rate (Nat.cast_pos.mpr hn) hl hp
  have hL' : 0 < L := by omega
  have ha : μ.A1 m R := by
    change (μ.resProfile m R P).s ≤ _
    linarith only [hd,Nat.cast_nonneg (α := ℝ) L]
  have hc : Covered μ m R P 1 (1-x^2) (-x) c :=
    profile_coverage μ m R P hL' (by norm_num) (by norm_num [x]) (by norm_num [x,abs_le])
      (Embedding.canonical_repr _ _) (Embedding.canonical_repr _ _) ha
      (by norm_num [c]) (by norm_num [c]) hi
  obtain ⟨K₀,hK⟩ := hc
  refine ⟨h,e,hd,K₀,fun K hk => ?_⟩
  obtain ⟨s,hs⟩ := hK K hk
  refine ⟨s,fun t ht => ?_⟩
  obtain ⟨hz,hz'⟩ := hs t ht
  exact ⟨hz,certify _ _ _ hL' hz'⟩

end Cond292.Flip
