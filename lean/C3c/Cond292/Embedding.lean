module

public import C3c.Cond292.Lift

@[expose] public section

/-! Canonical representatives of a finite group embedded in a residue vector. -/
noncomputable section
namespace Cond292.Embedding
variable {L : ℕ} {Ω G : Type} [AddCommGroup G] {m : Moduli L} (p : G →+ Res m)

def repr (f : Ω → G) (i : Ω) (j : Fin L) : ℤ := (p (f i) j).val

lemma canonical_repr (f : Ω → G) : Canonical m (repr p f) := by
  intro i j
  let _ : NeZero (m j).val := ⟨(m j).property.ne'⟩
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (ZMod.val_lt _)⟩

lemma residue_repr (f : Ω → G) :
    residue m ∘ repr p f = p ∘ f := by
  funext i j
  let _ : NeZero (m j).val := ⟨(m j).property.ne'⟩
  change ((↑(p (f i) j).val : ℤ) : ZMod (m j).val) = p (f i) j
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

lemma pad_profile (hp₀ : Function.Injective p) [Fintype Ω] (μ : Law Ω) (f g : Ω → G) :
    μ.resProfile m (repr p f) (repr p g) = μ.profile f g := by
  rw [Law.resProfile, residue_repr, residue_repr]
  have h (u : Ω → G) : μ.H (p ∘ u) = μ.H u :=
    μ.H_eq fun _ _ => (hp₀).eq_iff
  have ht : (p ∘ f) - 2 • (p ∘ g) = p ∘ (f - 2 • g) := by
    funext i
    simp [two_smul]
  have hp : (p ∘ f) + (p ∘ g) = p ∘ (f + g) := by funext i; simp
  have hq : (p ∘ f) - (p ∘ g) = p ∘ (f - g) := by funext i; simp
  rw [Law.profile, Law.profile, ht, hp, hq, h, h, h, h, h]
  congr 1
  apply μ.H_eq
  intro i j
  simp only [Function.comp_apply, Prod.mk.injEq, (hp₀).eq_iff]

end Cond292.Embedding
