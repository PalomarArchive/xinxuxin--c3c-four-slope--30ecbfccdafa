module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

public section

/-!
# Lower bound for the four-slope sum–difference constant `C₃c`

For finite sets `A B ⊆ ℤ` and `G ⊆ A × B`, write `A +_G λB = {a + λb : (a,b) ∈ G}`
and `A -_G B = {a - b : (a,b) ∈ G}`. The constant `C₃c` of Katz and Tao is the
least exponent `C` with
`|A -_G B| ≤ max(|A|, |B|, |A +_G B|, |A +_G 2B|) ^ C` for all such `A, B, G`.

The statement below says that for every `N₀` there are integer sets `A, B` and a
graph `G ⊆ A × B` on which `(a,b) ↦ a - b` is injective, the largest of the four
projection sizes `N` is at least `N₀`, and `|A -_G B| ≥ N ^ 1.699226404943128`.
In particular `C₃c ≥ 1.699226404943128`.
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
  sorry
