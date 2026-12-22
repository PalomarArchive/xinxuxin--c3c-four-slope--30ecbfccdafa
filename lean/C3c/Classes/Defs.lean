module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-! Finite laws, paper coordinates and the three residue classes. -/

@[expose] public section

noncomputable section
namespace C3c.Classes
open Real
open scoped Classical

def log₂ (x : ℝ) := log x / log 2

/-- Take Ω to be the finite support. Different atoms may give the same outputs. -/
structure Law (Ω : Type) [Fintype Ω] where
  p : Ω → ℝ
  pos : ∀ i, 0 < p i
  total : ∑ i, p i = 1

variable {Ω G : Type} [Fintype Ω] (μ : Law Ω)
variable {A B : Type}

def Law.mass (X : Ω → A) (x : A) : ℝ :=
  ∑ i, if X i = x then μ.p i else 0

/-- D1, summing over the atoms before grouping equal outputs. -/
def Law.H (X : Ω → A) : ℝ := ∑ i, μ.p i * (-log₂ (μ.mass X (X i)))

def Law.cond (X : Ω → A) (Y : Ω → B) := μ.H (fun i => (X i, Y i)) - μ.H Y

def Law.mutual (X : Ω → A) (Y : Ω → B) := μ.H X + μ.H Y - μ.H (fun i => (X i, Y i))

def Law.indep (X : Ω → A) (Y : Ω → B) :=
  ∀ (f : A → Prop) (g : B → Prop),
    (∑ i, if f (X i) ∧ g (Y i) then μ.p i else 0) =
      (∑ i, if f (X i) then μ.p i else 0) * (∑ i, if g (Y i) then μ.p i else 0)

structure Profile where
  s : ℝ
  t : ℝ
  plus : ℝ
  minus : ℝ
  D : ℝ
  J : ℝ

def Profile.M (P : Profile) := max (max P.s P.t) (max P.plus P.minus)

variable [AddCommGroup G] (S T : Ω → G)

def profile : Profile :=
  ⟨μ.H S, μ.H T, μ.H (S + T), μ.H (S - T),
    μ.H (fun i => S i - 2 • T i), μ.H (fun i => (S i, T i))⟩

def ValidExp_ent (C : ℝ) :=
  ∀ {ι : Type} [Fintype ι] (ν : Law ι) (X Y : ι → ℤ),
    ν.H (X - Y) ≤ C * max (max (ν.H X) (ν.H Y)) (max (ν.H (X + Y)) (ν.H (X + 2 • Y)))

def C3c_ent := sInf { C | ValidExp_ent C }

def Φ (M D J : ℝ) := (2 * D - J) / (M + D - J)
def Profile.rate (P : Profile) := Φ P.M P.D P.J
def Profile.Δ (P : Profile) := 2 * P.s + 2 * P.t + P.plus + 2 * P.minus - P.D - 3 * P.J
def Profile.E (P : Profile) := P.D - (P.s + P.t) / 2

structure Weights where
  r : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def Weights.L (w : Weights) (P : Profile) :=
  P.D + w.r * P.J - w.a * P.s - w.b * P.t - w.c * P.plus - w.d * P.minus

def gaussian (u v : ℝ) : Profile :=
  ⟨log₂ (1+u)/2, log₂ (1-u)/2, log₂ (2-2*v)/2, log₂ (2+2*v)/2,
    log₂ (5-3*u+4*v)/2, log₂ (1-u^2-v^2)/2⟩

def lift (P : Profile) (m : ℕ) (u v : ℝ) : Profile :=
  let Q := gaussian u v
  ⟨P.s + m * Q.s, P.t + m * Q.t, P.plus + m * Q.plus, P.minus + m * Q.minus,
    P.D + m * Q.D, P.J + m * Q.J⟩

abbrev Bits (n : ℕ) := Fin n → ZMod 2

def Bin (η : ℝ) (m : ℕ) :=
  ∃ (n : ℕ) (φ : G →+ Bits n),
    let W := fun i => φ (S i - T i)
    μ.cond S (fun i => (T i, W i)) ≤ η * m ∧ μ.cond T (fun i => (S i, W i)) ≤ η * m

def Block (k : ℝ) :=
  (∃ (n : ℕ) (φ : G →+ Bits n), (n : ℝ) ≤ k ∧ μ.cond S (φ ∘ S) ≤ k / 20) ∨
  ((profile μ S T).s = (profile μ S T).t ∧
    (profile μ S T).D ≤ (profile μ S T).t + k * log₂ 3)

/-- A finite independent product, split recursively by additive isomorphisms.
The allocation index is the exact sum of the leaf allocations. -/
inductive Blocks : {A : Type} → [AddCommGroup A] → (Ω → A) → (Ω → A) → ℝ → Prop
  | leaf {A : Type} [AddCommGroup A] {X Y : Ω → A} {k : ℝ}
      (hk : 0 ≤ k) (h : Block μ X Y k) : Blocks X Y k
  | split {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
      {X Y : Ω → A} {k l : ℝ} (e : A ≃+ B × C)
      (hi : μ.indep (fun i => ((e (X i)).1, (e (Y i)).1))
        (fun i => ((e (X i)).2, (e (Y i)).2)))
      (left : Blocks (fun i => (e (X i)).1) (fun i => (e (Y i)).1) k)
      (right : Blocks (fun i => (e (X i)).2) (fun i => (e (Y i)).2) l) :
      Blocks X Y (k + l)

def ProdClass (m : ℕ) := ∃ k : ℝ, k ≤ m ∧ Blocks μ S T k

def Exc (K : ℝ) (m : ℕ) := (profile μ S T).E ≤ K * m

end C3c.Classes
