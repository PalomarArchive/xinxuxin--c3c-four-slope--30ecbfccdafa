module

public import C3c.Classes.Limits
public import C3c.Classes.Membership
public import C3c.Classes.Lattice
public import C3c.Classes.BinomialBounds

/-! Theorem 1.3(b), Layer P. -/

@[expose] public section

namespace C3c.Classes
variable {Ω G : Type} [Fintype Ω] [AddCommGroup G] [Fintype G]
  (μ : Law Ω) (S T : Ω → G) {m : ℕ} (hm : 1 ≤ m) {u v : ℝ} (hd : u^2 + v^2 < 1)

include hm hd

theorem binary_bound (h : Bin μ S T (1/50000) m) :
    let P := lift (profile μ S T) m u v
    P.D > P.M → 2 * P.M > P.J → P.rate < 1.702978620110 := by
  intro P hD hJ
  have hrate := Weights.transfer binary_weights.1 hm (binary_residue μ S T h)
    (binary_gaussian hd) hD hJ
  exact hrate.trans binary_weights.2

theorem product_bound (h : ProdClass μ S T m) :
    let P := lift (profile μ S T) m u v
    P.D > P.M → 2 * P.M > P.J → P.rate < 1.727607151844 := by
  intro P hD hJ
  have hrate := Weights.transfer product_weights.1 hm (product_residue μ S T h)
    (product_gaussian hd) hD hJ
  exact hrate.trans product_weights.2

theorem excess_bound (h : Exc μ S T 2 m) :
    let P := lift (profile μ S T) m u v
    P.D > P.M → 2 * P.M > P.J → P.rate < 1.734435464403 := by
  intro P hD hJ
  have hrate := Weights.transfer excess_weights.1 hm (excess_residue μ S T h)
    (excess_gaussian hd) hD hJ
  exact hrate.trans_eq excess_weights.2

end C3c.Classes
