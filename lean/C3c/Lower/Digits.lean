module

public import C3c.Lower.Bounds

@[expose] public section

/-! The eight atoms of the mixed-modulus construction and their integer digits. -/
namespace C3c.Lower.Mixed

structure Atom where
  w : ℤ
  i : ℤ
  j : ℤ
  deriving DecidableEq

def table : List (Atom × ℕ) :=
  [(⟨0,-1,0⟩,43036), (⟨0,1,0⟩,4573659687), (⟨1,0,0⟩,6624438541560205),
   (⟨1,1,0⟩,1699209864359), (⟨0,0,1⟩,73067), (⟨0,1,1⟩,1494832),
   (⟨1,0,1⟩,56540717), (⟨0,0,0⟩,993373857616764097)]

def y (b : ℤ) (a : Atom) := if a.w = 0 then b else 1-b
def A (b : ℤ) (a : Atom) := b + 2*(1-2*b)*a.i
def B (b : ℤ) (a : Atom) := y b a + 2*(1-2*y b a)*a.j
def E (a : Atom) := if a.w = 0 then a.i-2*a.j else a.i+2*a.j-1

theorem table_ok : (table.map Prod.snd).sum = 10^18 ∧
    (table.map Prod.fst).Nodup ∧ ∀ p ∈ table, 0 < p.2 ∧ (p.1.w = 0 ∨ p.1.w = 1) := by
  decide

theorem digit_id (b : ℤ) (a : Atom) :
    A b a - 2*B b a = -b + 2*(1-2*b)*E a := by
  unfold A B E y
  split <;> ring

theorem digit_parities : ∀ p ∈ table, ∀ b ∈ ([0,1] : List ℤ),
    A b p.1 % 2 = b ∧ B b p.1 % 2 = y b p.1 ∧
    (A b p.1 + B b p.1) % 2 = p.1.w ∧ (A b p.1 - B b p.1) % 2 = p.1.w ∧
    (A b p.1 - 2*B b p.1) % 2 = b := by
  decide +kernel

/-- The finite alphabet checks used for collision probabilities modulo five. -/
theorem digit_ranges : ∀ p ∈ table, -2 ≤ E p.1 ∧ E p.1 ≤ 1 ∧
    -1 ≤ p.1.i ∧ p.1.i ≤ 1 ∧ 0 ≤ p.1.j ∧ p.1.j ≤ 1 := by
  decide

def fairTable : List ((ℤ × Atom) × ℕ) :=
  table.flatMap fun (a,n) => [((0,a),n), ((1,a),n)]

def histogram {α β : Type} [DecidableEq β] (t : List (α × ℕ)) (f : α → β) : List ℕ :=
  ((t.map fun p => f p.1).eraseDups).map fun v =>
    ((t.filter fun p => decide (f p.1 = v)).map Prod.snd).sum

noncomputable section

/-- Shannon entropy of a histogram of total weight d, in bits. -/
def bits (d : ℕ) (ns : List ℕ) : ℝ :=
  -(ns.map fun n : ℕ => (n : ℝ)/d * log₂ (n/d : ℝ)).sum

def I := bits (10^18) (histogram table Atom.i)
def G := bits (10^18) (histogram table Atom.j)
def Hw := bits (10^18) (histogram table Atom.w)
def e₀ := bits (10^18) (histogram table E)
def parity := bits (10^18) (histogram table fun a => E a % 2)
def U₀ := bits (10^18) (histogram table id)
def Q := bits (2*10^18) (histogram fairTable fun (b,a) => (a.w, A b a - B b a))

def u : ℝ := -0.000013359166646507
def x : ℝ := 0.019347090633174416
def γ : ℝ := 1.821457291947134349

def mixed : Profile :=
  ⟨1+I+γ/2*log₂ (1+u), 1+G+γ/2*log₂ (1-u),
   Hw+e₀+γ/2*log₂ (2-2*x), Q+γ/2*log₂ (2+2*x),
   1+e₀+γ/2*log₂ (5-3*u+4*x), 1+U₀+γ/2*log₂ (1-u^2-x^2)⟩

end
end C3c.Lower.Mixed
