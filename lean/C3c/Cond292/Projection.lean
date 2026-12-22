module

public import C3c.Cond292.Table
public import C3c.Cond292.Compression

@[expose] public section

/-! Separation of the target and joint digits by parity and residue mod five. -/
noncomputable section
namespace Cond292.Mixed

abbrev Word (n : ℕ) := Fin n → Letter
abbrev Matrix (n l : ℕ) := Hash.Matrix 5 n l
def prob (l : ℕ) := (Fintype.card (Hash.Tag 5 l) : ℝ)⁻¹

lemma target_separation : ∀ i j : Letter, F j = F i → (D j : ZMod 5) = D i → D j = D i := by
  decide

lemma joint_separation : ∀ i j : Letter, C j = C i →
    (A j : ZMod 5) = A i → (B j : ZMod 5) = B i → J j = J i := by
  decide

end Cond292.Mixed
