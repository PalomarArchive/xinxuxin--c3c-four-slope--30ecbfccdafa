module

public import C3c.Cond292.FlipCode
public import C3c.Cond292.Embedding

@[expose] public section

/-! The first n coordinates are binary. There is one odd modulus, and the
remaining positions are reserved for the Gaussian lift. -/
noncomputable section
namespace Cond292.Flip

abbrev Index (n t : ℕ) := Fin n ⊕ Option (Fin t)
variable {n t L : ℕ} (M : ℕ) [NeZero M]

def modulus : Index n t → ℕ+
  | .inl _ => 2
  | .inr none => ⟨M,Nat.pos_of_ne_zero (NeZero.ne M)⟩
  | .inr (some _) => 1

def entry (z : Group n M) : (i : Index n t) → ZMod (modulus M i).val
  | .inl i => z.1 i
  | .inr none => z.2
  | .inr (some _) => 0

variable (e : Fin L ≃ Index n t)

def pad : Group n M →+ Res (modulus M ∘ e) where
  toFun z i := entry M z (e i)
  map_zero' := by
    funext i
    change entry M 0 (e i) = 0
    generalize e i = k
    rcases k with i | _ | i <;> rfl
  map_add' z w := by
    funext i
    change entry M (z+w) (e i) = entry M z (e i) + entry M w (e i)
    generalize e i = k
    rcases k with i | _ | i
    · rfl
    · rfl
    · simp [entry]

lemma pad_injective : Function.Injective (pad M e) := by
  intro z w he
  have hi (k : Index n t) : entry M z k = entry M w k := by
    obtain ⟨i,rfl⟩ := e.surjective k
    exact congrFun he i
  exact Prod.ext (funext fun i => hi (.inl i)) (hi (.inr none))

end Cond292.Flip
