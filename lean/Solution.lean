module

public import C3c

public section

/-!
# Proof of the advertised statement

Derived from `C3c.Lower.theorem_1_1`, part (a).
-/

theorem C3c.lower_bound_sets :
    ∀ N₀ : ℕ, ∃ (A B : Finset ℤ) (G : Finset (ℤ × ℤ)),
      G ⊆ A ×ˢ B ∧
      N₀ ≤ max (max A.card B.card)
        (max (G.image fun z => z.1 + z.2).card (G.image fun z => z.1 + 2 * z.2).card) ∧
      Set.InjOn (fun z : ℤ × ℤ => z.1 - z.2) ↑G ∧
      ((G.image fun z => z.1 - z.2).card : ℝ) ≥
        ((max (max A.card B.card)
          (max (G.image fun z => z.1 + z.2).card (G.image fun z => z.1 + 2 * z.2).card) : ℕ) : ℝ)
          ^ ((1699226404943128 : ℝ) / 10 ^ 15) := by
  intro N₀
  obtain ⟨A, B, G, hG, hN, hinj, hcard⟩ := C3c.Lower.theorem_1_1.2.1 N₀
  have hs : C3c.size A B G = max (max A.card B.card)
      (max (G.image fun z => z.1 + z.2).card (G.image fun z => z.1 + 2 * z.2).card) := by
    simp [C3c.size, C3c.restrictedSum]
  refine ⟨A, B, G, hG, hs ▸ hN, hinj, ?_⟩
  rw [← hs]
  exact hcard
