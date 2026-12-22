module

public import C3c.Lower.Defs

@[expose] public section

noncomputable section
namespace C3c.Lower

def c₁ : ℝ := 1699226404943128 / 10^15

def EntropyBound (c : ℝ) : Prop :=
  ∃ μ : Law (ℤ × ℤ), H μ diff ≥ c * testMax μ ∧ c * testMax μ > 0

def SetBound (c : ℝ) : Prop :=
  ∀ N₀ : ℕ, ∃ (A B : Finset ℤ) (G : Finset (ℤ × ℤ)),
    G ⊆ A ×ˢ B ∧ size A B G ≥ N₀ ∧ Set.InjOn diff ↑G ∧
    ((G.image diff).card : ℝ) ≥ (size A B G : ℝ) ^ c

def Conclusion : Prop :=
  EntropyBound c₁ ∧ SetBound c₁ ∧ (∀ C, ValidExp_ent C → c₁ ≤ C) ∧
  c₁ ≤ C3c_ent ∧ c₁ ≤ C3c_set ∧ C3c_ent > c₁


end C3c.Lower
