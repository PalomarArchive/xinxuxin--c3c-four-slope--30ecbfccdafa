module

public import C3c.Classes.Corrections

/-! Mixed-modulus and single-projection frequency tables. Each row stores
(w,i,j) followed by the mass numerator. The symbol 3 represents −1. -/

@[expose] public section

namespace C3c.Classes

abbrev Letter := Fin 2 × Fin 4 × Fin 4
abbrev Table := List (Letter × ℕ)

def weight (t : Table) (f : Letter → ℕ) := (t.map fun a => a.2 * f a.1).sum

def Verified (t : Table) (d : ℕ) :=
  0 < d ∧ weight t (fun _ => 1) = d ∧
    weight t (fun a => price a.2.1) * 10^7 ≤ d * 332 ∧
    weight t (fun a => price a.2.2) * 10^7 ≤ d * 332

def mixed : Table :=
  [((0,3,0), 43036),
   ((0,1,0), 4573659687),
   ((1,0,0), 6624438541560205),
   ((1,1,0), 1699209864359),
   ((0,0,1), 73067),
   ((0,1,1), 1494832),
   ((1,0,1), 56540717),
   ((0,0,0), 993373857616764097)]

lemma mixed_check : Verified mixed (10^18) := by
  unfold Verified
  decide

def single : Table :=
  [((0,0,0), 99337385762214051076311332824464163050996270700884807938),
   ((1,0,0), 662443853618758958363396565894068142211733461298441163),
   ((1,1,0), 169920986057374873090581333625624255737415482756531),
   ((0,1,0), 457365967289150711606379358176267373685814560578),
   ((1,0,1), 5654071678287700942416525348875151980031621327),
   ((0,1,1), 149483230487461500687898114210078648340745303),
   ((0,0,1), 7306734444680333346612374712568199668584678),
   ((0,3,0), 4303644428816174562761345823502108680073386),
   ((1,3,1), 13646830309636039126530257669136863980),
   ((1,3,0), 4387939775225552986564911565392136),
   ((0,0,3), 1427780100149793664225779958916085),
   ((1,1,3), 160652257576934733486812688805685),
   ((1,1,1), 2316997341765596468749761669590),
   ((0,3,3), 472147651087099705037965374453),
   ((1,0,3), 1000836730801793445251308),
   ((0,2,1), 2182287208335298965093),
   ((1,2,0), 542973657311614664553),
   ((0,1,2), 41425044870979609),
   ((0,3,1), 3156314245276634),
   ((1,3,2), 438728528421693),
   ((1,2,3), 187058510355384),
   ((1,0,2), 151468506627),
   ((0,2,0), 66559257293),
   ((0,1,3), 34179704350),
   ((0,2,2), 4615),
   ((0,0,2), 8)]

lemma single_check : Verified single (10^56) := by
  unfold Verified
  decide

/-- Testing against arbitrary natural-valued functions specifies the exact
empirical distribution, including all the joint letter counts. -/
def HasType {n : ℕ} (t : Table) (d : ℕ) (z : Fin n → Letter) :=
  ∀ f : Letter → ℕ, (∑ j, f (z j)) * d = n * weight t f

lemma cost_of_type {n d : ℕ} {t : Table} {z : Fin n → Letter} (ht : HasType t d z)
    (hd : 0 < d) (f : Letter → ℕ) (hf : weight t f * 10^7 ≤ d*332) :
    (∑ j, f (z j)) * 10^7 ≤ n * 332 := by
  apply Nat.le_of_mul_le_mul_right _ hd
  calc
    _ = (∑ j, f (z j)) * d * 10^7 := by ring
    _ = n * (weight t f * 10^7) := by rw [ht, Nat.mul_assoc]
    _ ≤ n * (d * 332) := Nat.mul_le_mul_left _ hf
    _ = _ := by ring

lemma table_entropies {Ω : Type} [Fintype Ω] (μ : Law Ω) {n d : ℕ} {t : Table}
    (z : Ω → Fin n → Letter)
    (ht : ∀ i, HasType t d (z i)) (hv : Verified t d) :
    μ.H (fun i j => (z i j).2.1) ≤ 0.000036 * n ∧
    μ.H (fun i j => (z i j).2.2) ≤ 0.000036 * n := by
  obtain ⟨hd,_,hi,hj⟩ := hv
  exact ⟨correction_entropy μ (fun i j => (z i j).2.1) (fun i => cost_of_type (ht i) hd (fun a => price a.2.1) hi),
    correction_entropy μ (fun i j => (z i j).2.2) (fun i => cost_of_type (ht i) hd (fun a => price a.2.2) hj)⟩

end C3c.Classes
