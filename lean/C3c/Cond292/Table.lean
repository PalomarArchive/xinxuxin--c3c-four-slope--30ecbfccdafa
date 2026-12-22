module

public import C3c.Cond292.LinearHash
public import C3c.Cond292.KT
public import C3c.Cond292.LogBounds

@[expose] public section

/-! The sixteen equiprobable-bit refinements of the eight rows of the r3 table.
The entries in each consecutive pair correspond to b = 0 and b = 1. -/
noncomputable section
open Real Finset
namespace Cond292.Mixed

abbrev Letter := Fin 16

def weight : Letter → ℕ :=
  ![43036, 43036, 4573659687, 4573659687,
    6624438541560205, 6624438541560205, 1699209864359, 1699209864359,
    73067, 73067, 1494832, 1494832,
    56540717, 56540717, 993373857616764097, 993373857616764097]

def A : Letter → ℤ :=
  ![-2, 3, 2, -1, 0, 1, 2, -1, 0, 1, 2, -1, 0, 1, 0, 1]

def B : Letter → ℤ :=
  ![0, 1, 0, 1, 1, 0, 1, 0, 2, -1, 2, -1, -1, 2, 0, 1]

def W (i : Letter) := (A i + B i : ZMod 2)
def Q (i : Letter) := A i - B i
def D (i : Letter) := A i - 2 * B i
def J (i : Letter) := (A i, B i)
def F (i : Letter) := (D i : ZMod 2)
def C (i : Letter) := ((A i : ZMod 2), (B i : ZMod 2))

def den : ℕ := 2000000000000000000

def table : Law Letter where
  w i := (weight i : ℝ) / den
  pos i := by
    have hw : 0 < weight i := by fin_cases i <;> decide
    unfold den
    positivity
  total := by
    simp only [div_eq_mul_inv, ← sum_mul]
    norm_num [Fin.sum_univ_succ, weight, den]

def counts {G : Type} [DecidableEq G] (f : Letter → G) (i : Letter) :=
  ∑ j, if f j = f i then weight j else 0

lemma table_H {G : Type} [DecidableEq G] (f : Letter → G) :
    table.H f = ∑ i, (weight i : ℝ)/den * -log ((counts f i : ℝ)/den) := by
  have e (i : Letter) : table.mass f (f i) = (counts f i : ℝ)/den := by
    rw [Law.mass_E, Law.E, counts, Nat.cast_sum, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : f j = f i <;> simp [h, table, div_eq_mul_inv]
  simp only [Law.H, Law.E, e]
  rfl

lemma half :
    -6931471805599453094172322/10^25 ≤ log (1/2) ∧
    log (1/2) ≤ -6931471805599453094172321/10^25 := by
  rw [one_div, log_inv]
  constructor <;> linarith only [two.1, two.2]
