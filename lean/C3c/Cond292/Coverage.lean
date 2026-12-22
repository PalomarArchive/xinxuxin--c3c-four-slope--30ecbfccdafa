module

public import C3c.Cond292.LinearHash
public import C3c.Cond292.Uniform
public import C3c.Cond292.Rate

@[expose] public section

/-! Finite certificate for simultaneous rate attainment and hash transfer.
The hypotheses concern only the parent and the unhashed edge set. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Cond292.Hash

variable {I : Type} {n : ℕ} (S T : I → Vec n)

def child (s : Finset I) (hs : 0 < s.card) : Profile :=
  (Law.uniform s hs).profile (fun i => S i.val) (fun i => T i.val)

lemma test_max (s : Finset I) (hs : 0 < s.card) (x : ℝ) :
    (child S T s hs).M ≤ x ↔
      ∀ r, (Law.uniform s hs).H (fun i => tests S T r i.val) ≤ x := by
  constructor
  · intro h r
    simp only [Profile.M, max_le_iff] at h
    fin_cases r
    · exact h.1.1
    · exact h.1.2
    · exact h.2.1
    · exact h.2.2
  · intro h
    exact max_le (max_le (h 0) (h 1)) (max_le (h 2) (h 3))

lemma child_profile {s : Finset I} (hs : 0 < s.card) {t : Fin 4} {k : ℕ} {K V : ℝ}
    (hk : 0 < K) (h : Selected (S - 2 • T) (tests S T) t k K V s) :
    let P := child S T s hs
    P.d = log k ∧ P.j = log k ∧ log k - log (K+1) ≤ P.M ∧ P.M ≤ log (V+1) := by
  have hi : Set.InjOn (fun i => (S i, T i)) s := by
    intro i hi j hj he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    apply h.inj hi hj
    simp [h₁,h₂]
  dsimp only
  rw [← h.size]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have eq : ((fun i : s => S i.val) - 2 • (fun i : s => T i.val)) =
        (fun i : s => (S - 2 • T) i.val) := by funext i; rfl
    dsimp only [child, Law.profile]
    rw [eq]
    exact Law.uniform_H_inj s hs (S - 2 • T) h.inj
  · exact Law.uniform_H_inj s hs (fun i => (S i,T i)) hi
  · exact (Law.uniform_H_lower s hs (tests S T t) (K+1) (by positivity) h.lower).trans
      (((test_max S T s hs _).mp le_rfl) t)
  · apply (test_max S T s hs _).mpr
    intro r
    apply (Law.uniform_H_upper s hs (tests S T r)).trans
    apply log_le_log _ (h.upper r)
    apply Nat.cast_pos.mpr
    let : DecidableEq (Vec n) := fun x y => Classical.propDecidable (x = y)
    exact card_pos.mpr ((card_pos.mp hs).image _)

variable [Fintype I] {p a : ℕ} [Fact p.Prime]

/-- (iv), finite selection step only. The same child achieves c and satisfies (9). -/
theorem simultaneous (P : Profile) (L : ℕ) (b η c : ℝ) (t : Fin 4) (k : ℕ) (K V : ℝ)
    (hj : Function.Injective (fun i => (S i, T i)))
    (hsep : ∀ r, separates p (univ.image (tests S T r)))
    (hk : 0 < K) (hv : 0 < V) (hk' : 0 < k)
    (hs : 2*k*(Fintype.card (Tag p a))^2 ≤ Fintype.card I)
    (hD : ∀ i, (fiber (S - 2 • T) i).card * (Fintype.card (Tag p a):ℝ)⁻¹ ≤ 1/8)
    (hU : ∀ i, (fiber (tests S T t) i).card * (Fintype.card (Tag p a):ℝ)⁻¹ ≤ K/16)
    (hV : ∀ r, (univ.image (tests S T r)).card * (Fintype.card (Tag p a):ℝ)⁻¹ ≤ V/16)
    (hjoint : log k ≤ b * (P.j - 2*P.k + η*L))
    (htest : b * (P.M - P.k - η*L) ≤ log k - log (K+1))
    (hpos : 0 < log k - log (K+1)) (hc : 0 < c) (hrate : c * log (V+1) ≤ log k) :
    ∃ (h : Matrix p n a) (y : Tag p a × Tag p a) (s : Finset I) (h₀ : 0 < s.card),
      let Q := child S T s h₀
      (∀ i ∈ s, tags S T h i = y) ∧ Set.InjOn (S - 2 • T) s ∧
      P.transfer Q L b η ∧ 0 < c*Q.M ∧ c*Q.M ≤ Q.d := by
  obtain ⟨h,y,s,hy,hsel⟩ := common S T t k K V hj hsep hk hv hk' hs hD hU hV
  have h₀ : 0 < s.card := hsel.size.symm ▸ hk'
  obtain ⟨hd,hj',hl,hu⟩ := child_profile S T h₀ hk hsel
  exact ⟨h,y,s,h₀,hy,hsel.inj,⟨hj'.le.trans hjoint, htest.trans hl⟩,
    mul_pos hc (hpos.trans_le hl), (mul_le_mul_of_nonneg_left hu hc.le).trans
      (hrate.trans hd.ge)⟩

end Cond292.Hash
