module

public import C3c.Classes.Binomial
public import C3c.Classes.GaussianEntropy

/-! Bounds for the entropy of even binomial noise, and the product
comparison with explicit axis and diagonal noise laws. -/

@[expose] public section

noncomputable section
namespace C3c.Classes.FiniteNoise
open Real Set

lemma binomial_upper (n : ℕ) :
    (binom n).H id ≤ G (n/4+1/12) := by
  apply le_of_mul_le_mul_right _ (log_pos (by norm_num : (1:ℝ) < 2))
  rw [binom_H]
  refine entropy_upper (binom n) (fun i => (i.val:ℝ)-n/2) ?_ (variance n).le
  intro i j he
  rw [Set.disjoint_left]
  intro x hi hj
  obtain ⟨h₁,h₂⟩ := hi
  obtain ⟨h₃,h₄⟩ := hj
  rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun h => he (Fin.ext h)) with hl|hr
  · have : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast hl
    linarith
  · have : (j.val:ℝ)+1 ≤ i.val := by exact_mod_cast hr
    linarith

lemma binomial_bounds {K : ℕ} (he : Even K) (hk : 0 < K) :
    G (K/4) - 1/K ≤ (binom K).H id ∧ (binom K).H id ≤ G (K/4+1/12) := by
  obtain ⟨l, rfl⟩ := he
  rw [← two_mul]
  refine ⟨?_,binomial_upper _⟩
  push_cast
  exact binomial_lower (by omega : 0 < l)

/-- The finite-noise functional for a one-coordinate profile increment.
The first two hypotheses identify the axis entropies, the joint adds both.
Conditioning on the residues gives the diagonal and target hypotheses. -/
lemma binomial_product {K : ℕ} (hk : 2^20 ≤ K) {Q : Profile}
    (hs : Q.s = (binom K).H id) (ht : Q.t = (binom K).H id)
    (hj : Q.J = 2*(binom K).H id)
    (hp : (binom (2*K)).H id ≤ Q.plus) (hm : (binom (2*K)).H id ≤ Q.minus)
    (hd : Q.D ≤ G (5*(K/4)+1+1/12)) :
    product.L Q < -((3-product.r)/3 * log₂ 3) := by
  have h := binomial_lower (by omega : 0 < K)
  have hk' : (2:ℝ)^20 ≤ K := by exact_mod_cast hk
  rw [show 2*(K:ℝ)/4 = 2*(K/4) by ring] at h
  exact product_noise hk' hs ht hj (binomial_upper K) (h.trans hp) (h.trans hm) hd

end C3c.Classes.FiniteNoise
