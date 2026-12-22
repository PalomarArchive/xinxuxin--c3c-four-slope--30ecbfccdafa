module

public import C3c.Cond292.Split
public import C3c.Cond292.Embedding

@[expose] public section

/-! Embed the three strings into blocks of moduli two, four and five.
Unused coordinates have modulus one. -/
noncomputable section
namespace Cond292.Mixed.Split

variable {n m l t L : ℕ} {Ω : Type}
abbrev Index (n m l t : ℕ) := Fin n ⊕ Fin m ⊕ Fin l ⊕ Fin t

def modulus : Index n m l t → ℕ+
  | .inl _ => 2
  | .inr (.inl _) => 4
  | .inr (.inr (.inl _)) => 5
  | .inr (.inr (.inr _)) => 1

def entry (z : Out n m l) : (i : Index n m l t) → ZMod (modulus i).val
  | .inl i => z.1 i
  | .inr (.inl i) => z.2.1 i
  | .inr (.inr (.inl i)) => z.2.2 i
  | .inr (.inr (.inr _)) => 0

variable (e : Fin L ≃ Index n m l t)

def pad : Out n m l →+ Res (modulus ∘ e) where
  toFun z i := entry z (e i)
  map_zero' := by
    funext i
    change entry 0 (e i) = 0
    generalize e i = k
    rcases k with i | i | i | i <;> rfl
  map_add' z w := by
    funext i
    change entry (z+w) (e i) = entry z (e i) + entry w (e i)
    generalize e i = k
    rcases k with i | i | i | i
    · rfl
    · rfl
    · rfl
    · simp [entry]

lemma pad_injective : Function.Injective (pad e) := by
  intro z w he
  have hi (k : Index n m l t) : entry z k = entry w k := by
    obtain ⟨i,rfl⟩ := e.surjective k
    exact congrFun he i
  exact Prod.ext (funext fun i => hi (.inl i)) (Prod.ext (funext fun i => hi (.inr (.inl i)))
    (funext fun i => hi (.inr (.inr (.inl i)))))

abbrev repr (f : Ω → Out n m l) := Embedding.repr (pad e) f

end Cond292.Mixed.Split
