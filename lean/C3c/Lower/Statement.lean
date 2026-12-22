module

public import C3c.Lower.Assembly

@[expose] public section
/-! # Theorem 1.1 over the integers

The construction uses the coordinates S = X+Y, T = Y. Its target S−2T
is X−Y. The four tests S, T, S+T, S−T recover the tests below.

* `Mixed.certificate` encloses the rate using rational arithmetic.
* `Noise.noisePair_u` gives the finite binomial lift with nonzero asymmetry.
* `Mixed.good_matrices` selects a pair of projections by averaging two
  decoding losses. The systematic binary matrix has full rank by construction.
* `Mixed.stronger_sets` combines the one-sided bounds with amplification,
  using an exponent strictly larger than `c₁`.
* `conclusion_of_sets` uses the uniform law on a graph with injective
  difference. The two infima are bounded independently.
-/

namespace C3c.Lower

/-- Theorem 1.1 (b), (a) and the corollary on valid exponents. -/
theorem theorem_1_1 :
    (∃ μ : Law (ℤ × ℤ), H μ diff ≥ c₁ * testMax μ ∧ c₁ * testMax μ > 0) ∧
    (∀ N₀ : ℕ, ∃ (A B : Finset ℤ) (G : Finset (ℤ × ℤ)),
      G ⊆ A ×ˢ B ∧ size A B G ≥ N₀ ∧ Set.InjOn diff ↑G ∧
      ((G.image diff).card : ℝ) ≥ (size A B G : ℝ) ^ c₁) ∧
    (∀ C, ValidExp_ent C → c₁ ≤ C) ∧ c₁ ≤ C3c_ent ∧ c₁ ≤ C3c_set ∧ C3c_ent > c₁ :=
  conclusion_of_sets Mixed.rate_bounds.1 Mixed.stronger_sets

end C3c.Lower
