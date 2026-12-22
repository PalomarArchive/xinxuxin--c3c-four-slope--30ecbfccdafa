module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Abel

@[expose] public section

/-! Finite laws, paper coordinates and the quantities in D1–D4 and D10.
A law is presented on its finite sample space with positive atom weights.
Observations need not be injective. Every finitely supported pair law has
such a presentation by taking its support as the sample space. -/

noncomputable section
open Finset Real
open scoped Classical
namespace Cond292

structure Law (Ω : Type) [Fintype Ω] where
  w : Ω → ℝ
  pos : ∀ i, 0 < w i
  total : ∑ i, w i = 1

structure Profile where
  s : ℝ
  t : ℝ
  p : ℝ
  q : ℝ
  d : ℝ
  j : ℝ

def Profile.M (P : Profile) := max (max P.s P.t) (max P.p P.q)
def Profile.k (P : Profile) := P.j - P.d
def Φ (M D J : ℝ) := (2 * D - J) / (M + D - J)
def Profile.A (P : Profile) := Φ P.M P.d P.j
def weighted (s t p q : ℝ) := 1.565*s + 1.71*t + 0.855*p + 1.71*q

def Profile.margin (P : Profile) (L : ℕ) : Prop :=
  P.d + 2.42 * P.j ≤ weighted P.s P.t P.p P.q - 0.000048 * L

def Profile.transfer (P Q : Profile) (L : ℕ) (b η : ℝ) : Prop :=
  Q.j ≤ b * (P.j - 2 * P.k + η * L) ∧ Q.M ≥ b * (P.M - P.k - η * L)

variable {Ω G B : Type} [Fintype Ω]

namespace Law
variable (μ : Law Ω)
def E (f : Ω → ℝ) := ∑ i, μ.w i * f i
def mass (f : Ω → B) (b : B) := ∑ i ∈ univ.filter (fun i => f i = b), μ.w i
/-- Entropy in nats, evaluated by summing the information over atoms. -/
def H (f : Ω → B) := μ.E fun i => -log (μ.mass f (f i))
def bits (f : Ω → B) := μ.H f / log 2
def cond {C : Type} (f : Ω → B) (g : Ω → C) := μ.H (fun i => (f i, g i)) - μ.H g

variable [AddCommGroup G]
def profile (S T : Ω → G) : Profile :=
  ⟨μ.H S, μ.H T, μ.H (S + T), μ.H (S - T), μ.H (S - 2 • T),
    μ.H fun i => (S i, T i)⟩
end Law

def ValidExp_ent (c : ℝ) : Prop :=
  ∀ (Ω : Type) [Fintype Ω] (μ : Law Ω) (X Y : Ω → ℤ),
    μ.bits (X - Y) ≤ c * max (max (μ.bits X) (μ.bits Y))
      (max (μ.bits (X + Y)) (μ.bits (X + 2 • Y)))
def C3c_ent := sInf {c | ValidExp_ent c}

/-- Restricted sumset in the original integer coordinates. -/
def restricted (E : Finset (ℤ × ℤ)) (l : ℤ) :=
  E.image fun e => e.1 + l * e.2

def ValidExp_set (c : ℝ) : Prop :=
  ∀ (A B : Finset ℤ) (E : Finset (ℤ × ℤ)), E.Nonempty → E ⊆ A ×ˢ B →
    ((restricted E (-1)).card : ℝ) ≤
      ((max (max A.card B.card) (max (restricted E 1).card (restricted E 2).card) : ℕ) : ℝ) ^ c
def C3c_set := sInf {c | ValidExp_set c}

abbrev Vec (L : ℕ) := Fin L → ℤ
abbrev Moduli (L : ℕ) := Fin L → ℕ+
variable {L : ℕ}
abbrev Res (m : Moduli L) := (i : Fin L) → ZMod (m i).val
def residue (m : Moduli L) : Vec L →+ Res m where
  toFun x i := (x i : ZMod (m i).val)
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

abbrev Row := ℤ × ℤ
def sRow : Row := (1, 0)
def tRow : Row := (0, 1)
def pRow : Row := (1, 1)
def qRow : Row := (1, -1)
def dRow : Row := (1, -2)

def readout (S T : Ω → Vec L) (l : Row) := l.1 • S + l.2 • T
def scaled (m : Moduli L) (S : Ω → Vec L) (j : Fin L) (i : Ω) : ℝ :=
  (S i j : ℝ) / (m j).val

/-- Symmetric matrix with diagonal a, b and off-diagonal c. -/
structure Cov where
  a : ℝ
  b : ℝ
  c : ℝ

def Cov.det (C : Cov) := C.a * C.b - C.c ^ 2
def Cov.quad (C : Cov) (l : Row) :=
  (l.1 : ℝ)^2 * C.a + (l.2 : ℝ)^2 * C.b + 2 * l.1 * l.2 * C.c
def Cov.g (C : Cov) (l : Row) := 1/2 * log (2 * π * exp 1 * C.quad l)
def Cov.gJ (C : Cov) := log (2 * π * exp 1) + 1/2 * log C.det

namespace Law
variable (μ : Law Ω) (m : Moduli L) (S T : Ω → Vec L)
def center (f : Ω → ℝ) (i : Ω) := f i - μ.E f
def cov (f g : Ω → ℝ) := μ.E fun i => μ.center f i * μ.center g i
def avgCov (S T : Ω → Vec L) :=
  (∑ j, μ.cov (scaled m S j) (scaled m T j)) / (L : ℝ)
def sigma : Cov :=
  ⟨μ.avgCov m S S + 1/12, μ.avgCov m T T + 1/12, μ.avgCov m S T⟩

def resProfile := μ.profile (residue m ∘ S) (residue m ∘ T)
def quotient (l : Row) :=
  μ.cond (readout S T l) (residue m ∘ readout S T l)
def quotientJ := (μ.profile S T).j - (μ.resProfile m S T).j
def gap (l : Row) := L * (μ.sigma m S T).g l - μ.quotient m S T l
def loss := weighted (μ.gap m S T sRow) (μ.gap m S T tRow)
  (μ.gap m S T pRow) (μ.gap m S T qRow)
def A1 : Prop := μ.H (residue m ∘ S) ≤ 0.383 * L
def A2 : Prop := μ.loss m S T ≤ 0.0001168 * L
end Law
end Cond292
