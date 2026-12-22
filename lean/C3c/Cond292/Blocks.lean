module

public import C3c.Cond292.Counts
public import C3c.Cond292.Amplify

@[expose] public section

/-! Typical blocks are distinct pairs of integer vectors. A fixed prime
separates all single-letter test coordinates for every block length. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Cond292.Hash
variable {Ω : Type} {L b : ℕ} (S T : Ω → Vec L)

def block (S : Ω → Vec L) (x : Fin b → Ω) : Vec (b*L) :=
  fun i => S (x (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

def edge (x : Fin b → Ω) := (block S x, block T x)

lemma block_eq (x y : Fin b → Ω) : block S x = block S y ↔ S ∘ x = S ∘ y := by
  constructor
  · intro h
    funext i j
    simpa [block] using congrFun h (finProdFinEquiv (i,j))
  · intro h
    funext i
    exact congrFun (congrFun h _) _

lemma edge_eq (x y : Fin b → Ω) :
    edge S T x = edge S T y ↔
      (fun i => (S i,T i)) ∘ x = (fun i => (S i,T i)) ∘ y := by
  simp only [edge, Prod.mk.injEq, block_eq]
  constructor
  · exact fun h => funext fun i => Prod.ext (congrFun h.1 i) (congrFun h.2 i)
  · exact fun h => ⟨funext fun i => (Prod.mk.inj (congrFun h i)).1,
      funext fun i => (Prod.mk.inj (congrFun h i)).2⟩

variable (s : Finset (Fin b → Ω))

abbrev Edges := ↥(s.image (edge S T))
def left (e : Edges S T s) := e.val.1
def right (e : Edges S T s) := e.val.2

lemma edge_inj : Function.Injective (fun i => (left S T s i,right S T s i)) :=
  fun _ _ h => Subtype.ext h

lemma test_commute (r : Fin 4) (x : Fin b → Ω) (e : Edges S T s) (h : edge S T x = e.val) :
    block (tests S T r) x = tests (left S T s) (right S T s) r e := by
  fin_cases r <;> simp [tests, left, right, ← h, edge] <;> rfl

lemma target_commute (x : Fin b → Ω) (e : Edges S T s) (h : edge S T x = e.val) :
    block (S - 2 • T) x = (left S T s - 2 • right S T s) e := by
  simp only [Pi.sub_apply, Pi.smul_apply, left, right, ← h, edge]
  rfl

def Faithful (p : ℕ) : Prop :=
  ∀ r i j k, (tests S T r i k : ZMod p) = tests S T r j k →
    tests S T r i k = tests S T r j k

lemma block_separates {p : ℕ} (h : Faithful S T p) (r : Fin 4) :
    separates p (univ.image (tests (left S T s) (right S T s) r)) := by
  intro u hu v hv hn
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  obtain ⟨x,_,hx⟩ := mem_image.mp i.property
  obtain ⟨y,_,hy⟩ := mem_image.mp j.property
  rw [← test_commute S T s r x i hx, ← test_commute S T s r y j hy] at hn ⊢
  by_contra! he
  exact hn (funext fun k => h r _ _ _ (he k))

variable [Fintype Ω]

lemma faithful_prime : ∃ p, Nat.Prime p ∧ Faithful S T p := by
  let d (z : Fin 4 × Ω × Ω × Fin L) :=
    (tests S T z.1 z.2.1 z.2.2.2 - tests S T z.1 z.2.2.1 z.2.2.2).natAbs
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (univ.sup d + 1)
  refine ⟨p, hpr, ?_⟩
  intro r i j k he
  by_contra hn
  have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he.symm)
  rw [Int.natAbs_natCast] at hd
  have h₁ : p ≤ d (r,i,j,k) := Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hn))
    hd
  exact (Nat.not_succ_le_self _) (hp.trans (h₁.trans (le_sup (mem_univ _))))

variable (μ : Law Ω)

abbrev Obs := Option (Option (Fin 4))
def readings : Obs → Ω → ℝ
  | none => μ.info (fun i => (S i,T i))
  | some none => μ.info (S - 2 • T)
  | some (some r) => μ.info (tests S T r)

lemma max_test :
    (∀ r, μ.H (tests S T r) ≤ (μ.profile S T).M) ∧
    ∃ t, μ.H (tests S T t) = (μ.profile S T).M := by
  let P := μ.profile S T
  constructor
  · intro r
    fin_cases r
    · exact le_max_of_le_left (le_max_left P.s P.t)
    · exact le_max_of_le_left (le_max_right P.s P.t)
    · exact le_max_of_le_right (le_max_left P.p P.q)
    · exact le_max_of_le_right (le_max_right P.p P.q)
  · rcases le_total (max P.s P.t) (max P.p P.q) with h|h
    · rcases le_total P.p P.q with he|he
      · exact ⟨3, ((max_eq_right h).trans (max_eq_right he)).symm⟩
      · exact ⟨2, ((max_eq_right h).trans (max_eq_left he)).symm⟩
    · rcases le_total P.s P.t with he|he
      · exact ⟨1, ((max_eq_left h).trans (max_eq_right he)).symm⟩
      · exact ⟨0, ((max_eq_left h).trans (max_eq_left he)).symm⟩

end Cond292.Hash
