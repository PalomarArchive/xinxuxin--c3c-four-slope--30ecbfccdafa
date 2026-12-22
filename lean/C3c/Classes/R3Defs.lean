module

public import C3c.Classes.Membership
public import C3c.Lower.Margin
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Coordinates for Proposition 8.1. We use the sample, digits and word space
of Theorem 1.1. The paper retains all n parity bits, including those already
recoverable from the order-four rows of the systematic projection. -/

@[expose] public section
noncomputable section
namespace C3c.Classes.R3
open C3c.Lower Mixed Proj Amp Filter
open scoped Classical

/-- Enumerate the admissible lengths by positive k. The value at zero is
irrelevant for eventual statements and the lower limit. -/
def N (k : ℕ) := 10^18 * k
def L (k : ℕ) := 1821457291947134349 * k
def overhead (n : ℕ) := (n : ℝ) ^ ((2 : ℝ)/3)
def rows₄ (n : ℕ) := ⌈(n:ℝ)*e₀/2 + overhead n⌉₊
def rows₅ (n : ℕ) := ⌈((n:ℝ)*e₀/2 + overhead n) / log₂ 5⌉₊

/-- Restrict a finitely supported law to its positive atoms. -/
def onSupport {α : Type} (μ : C3c.Law α) : Law μ.support where
  p i := μ.mass i.val
  pos i := μ.positive _ i.property
  total := (Finset.sum_attach μ.support μ.mass).trans μ.total

/-- Paper §7. Frequencies are tested against every function of the table
row. Its weight is part of the Lower sample and is fixed by the atom. -/
def ExactType {n : ℕ} (p : Word n) :=
  Valid p ∧ ∀ f : Atom × ℕ → ℝ,
    (∑ i, f (atom (p i), (p i).2)) = n * draw.avg (fun a => f (atom a, a.2))

def UniformType {n : ℕ} (μ : C3c.Law (Word n)) :=
  (∀ p, p ∈ μ.support ↔ ExactType p) ∧
  (∀ p ∈ μ.support, μ.mass p = (μ.support.card : ℝ)⁻¹)

abbrev Group (n m l : ℕ) := Bits n × Row m 4 × Row l 5

/-- Allow arbitrary additive rows in the last two components. In particular
this covers every pair of matrices in the decoding lemma. -/
structure Data (n : ℕ) where
  μ : C3c.Law (Word n)
  π : Vec n →+ Group n (rows₄ n) (rows₅ n)
  binary : ∀ v, (π v).1 = Proj.parity v

variable {n : ℕ} (B : Data n)

def Data.R (p : B.μ.support) := B.π (read da p.val)
def Data.Q (p : B.μ.support) := B.π (read db p.val)
def Data.P := profile (onSupport B.μ) B.R B.Q
def Data.lifted (m : ℕ) := lift B.P m u x

/-- The two estimates specifying the choice of matrices in §7. -/
def Data.Decoding :=
  n * (1 + e₀) - 4 * log₂ (Real.exp 1 * Real.sqrt n) - 1 ≤ B.P.D ∧
  n * (1 + U₀) - 8 * log₂ (Real.exp 1 * Real.sqrt n) - 1 ≤ B.P.J

/-- Record the B1 witness as well as the three class predicates. -/
def Data.Conditions (m : ℕ) :=
  let ν := onSupport B.μ
  let φ : Group n (rows₄ n) (rows₅ n) →+ Bits n := AddMonoidHom.fst _ _
  1 ≤ m ∧ u^2 + x^2 < 1 ∧
  Bin ν B.R B.Q (1/50000) m ∧
  ((n:ℝ) ≤ m ∧ ν.cond B.R (φ ∘ B.R) ≤ m / 20) ∧
  Blocks ν B.R B.Q m ∧ ProdClass ν B.R B.Q m ∧ Exc ν B.R B.Q 2 m

def star := C3c.Φ Mixed.mixed.M Mixed.mixed.D Mixed.mixed.J

end C3c.Classes.R3
