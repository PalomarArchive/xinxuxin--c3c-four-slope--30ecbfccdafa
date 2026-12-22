module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

/-! Finite laws, the four tests and the two integer exponents (D1–D4). -/

noncomputable section
namespace C3c
open scoped Classical

def log₂ (x : ℝ) : ℝ := Real.log x / Real.log 2

structure Law (α : Type*) where
  support : Finset α
  mass : α → ℝ
  positive : ∀ a ∈ support, 0 < mass a
  outside : ∀ a ∉ support, mass a = 0
  total : ∑ a ∈ support, mass a = 1

variable {α β δ : Type*}

def entropy (μ : Law α) : ℝ := -∑ a ∈ μ.support, μ.mass a * log₂ (μ.mass a)

/-- Entropy of a pushforward, with equal images grouped before taking logs. -/
def H (μ : Law α) (f : α → β) : ℝ :=
  -∑ b ∈ μ.support.image f,
    let p := ∑ a ∈ μ.support with f a = b, μ.mass a
    p * log₂ p

def condH (μ : Law α) (f : α → β) (g : α → δ) : ℝ :=
  H μ (fun a => (f a, g a)) - H μ g

def mutualInfo (μ : Law α) (f : α → β) (g : α → δ) : ℝ :=
  H μ f + H μ g - H μ (fun a => (f a, g a))

def binaryEntropy (p : ℝ) : ℝ := -p * log₂ p - (1-p) * log₂ (1-p)

structure Profile where
  s : ℝ
  t : ℝ
  plus : ℝ
  minus : ℝ
  D : ℝ
  J : ℝ

def Profile.M (p : Profile) := max (max p.s p.t) (max p.plus p.minus)

def profile {G : Type*} [AddCommGroup G] (μ : Law (G × G)) : Profile :=
  ⟨H μ Prod.fst, H μ Prod.snd, H μ (fun z => z.1 + z.2), H μ (fun z => z.1 - z.2),
    H μ (fun z => z.1 - 2 • z.2), entropy μ⟩

def Φ (M D J : ℝ) := (2*D-J) / (M+D-J)

def testMax (μ : Law (ℤ × ℤ)) : ℝ :=
  max (max (H μ Prod.fst) (H μ Prod.snd))
    (max (H μ (fun z => z.1 + z.2)) (H μ (fun z => z.1 + 2*z.2)))

def diff (z : ℤ × ℤ) : ℤ := z.1 - z.2

def ValidExp_ent (C : ℝ) : Prop := ∀ μ : Law (ℤ × ℤ), H μ diff ≤ C * testMax μ

def C3c_ent : ℝ := sInf {C | ValidExp_ent C}

def restrictedSum (G : Finset (ℤ × ℤ)) (k : ℤ) :=
  G.image fun z => z.1 + k*z.2

def size (A B : Finset ℤ) (G : Finset (ℤ × ℤ)) :=
  max (max A.card B.card) (max (restrictedSum G 1).card (restrictedSum G 2).card)

def ValidExp_set (C : ℝ) : Prop :=
  ∀ (A B : Finset ℤ) (G : Finset (ℤ × ℤ)), G ⊆ A ×ˢ B → G.Nonempty →
    ((G.image diff).card : ℝ) ≤ (size A B G : ℝ) ^ C

def C3c_set : ℝ := sInf {C | ValidExp_set C}

end C3c
