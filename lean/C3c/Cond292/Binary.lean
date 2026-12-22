module

public import C3c.Cond292.TableBounds

@[expose] public section

/-! The mod-four part of the r3 projection. Take K to read the first p bits,
and the binary matrix to be [H | I]. This ensures the required completion
deterministically. Its entries in the mod-four map are the lifts 0 and 1. -/
noncomputable section
open Finset
namespace Cond292.Mixed.Split

def low : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide) _
def high (u : ZMod 4) : ZMod 2 := ↑(u.val / 2)
def twice : ZMod 2 →+ ZMod 4 where
  toFun u := 2*(u.val : ZMod 4)
  map_zero' := by decide
  map_add' := by decide

lemma digits : ∀ u v : ZMod 4, low u = low v →
    u - v = twice (high u - high v) := by decide

lemma recover : ∀ u v : ZMod 4, low u = low v → high u = high v → u = v := by decide

lemma twice_mul : ∀ x y : ZMod 2, twice x * (y.val : ZMod 4) = twice (x*y) := by decide

lemma twice_inj : Function.Injective twice := by
  unfold Function.Injective
  decide

variable {n p m : ℕ}
abbrev Layout (n p m : ℕ) := Fin n ≃ Fin p ⊕ Fin m
abbrev Binary (p m : ℕ) := Hash.Matrix 2 p m

variable (e : Layout n p m)

def head (v : Vec n) (i : Fin p) := v (e.symm (.inl i))
def tail (v : Vec n) (i : Fin m) := v (e.symm (.inr i))
def first (v : Vec n) : Hash.Tag 2 p := fun i => head e v i
def check (h : Binary p m) (v : Vec n) : Hash.Tag 4 m :=
  fun j => tail e v j + ∑ i, (head e v i : ZMod 4) * ((h i j).val : ZMod 4)

lemma parity (h : Binary p m) {v w : Vec n}
    (hk : first e v = first e w) (hl : check e h v = check e h w) :
    ∀ i, (v i : ZMod 2) = w i := by
  intro i
  obtain ⟨k,rfl⟩ := e.symm.surjective i
  rcases k with i | j
  · exact congrFun hk i
  · have hs (i) : (head e v i : ZMod 2) = head e w i := congrFun hk i
    have hh := congrArg low (congrFun hl j)
    simp only [check, map_add, map_sum, map_mul, map_intCast, hs, add_left_inj] at hh
    exact hh

def diff (v w : Vec n) (i : Fin n) : ZMod 2 :=
  high (v i : ZMod 4) - high (w i : ZMod 4)

def syndrome (h : Binary p m) (d : Hash.Tag 2 n) : Hash.Tag 2 m :=
  fun j => d (e.symm (.inr j)) + ∑ i, d (e.symm (.inl i)) * h i j

lemma syndrome_zero (h : Binary p m) {v w : Vec n}
    (hf : ∀ i, (v i : ZMod 2) = w i) (hl : check e h v = check e h w) :
    syndrome e h (diff v w) = 0 := by
  have hd (i) : (v i : ZMod 4) - w i = twice (diff v w i) := by
    apply digits
    simp only [map_intCast, hf]
  funext j
  have he := sub_eq_zero.mpr (congrFun hl j)
  simp only [check, add_sub_add_comm, ← sum_sub_distrib, ← sub_mul, tail, head, hd,
    twice_mul, ← map_sum, ← map_add] at he
  exact twice_inj (he.trans twice.map_zero.symm)

lemma syndrome_prob {d : Hash.Tag 2 n} (hd : ∃ i, d i ≠ 0) :
    ((Hash.flat (Binary p m)).E fun h => if syndrome e h d = 0 then 1 else 0) ≤
      (Fintype.card (Hash.Tag 2 m) : ℝ)⁻¹ := by
  by_cases hb : ∃ i, d (e.symm (.inl i)) ≠ 0
  · apply le_of_eq
    refine Eq.trans ?_ (Hash.balanced (fun h => syndrome e h d) ?_)
    · apply congrArg (Hash.flat (Binary p m)).E
      funext h
      by_cases hh : syndrome e h d = 0 <;> simp [hh]
    obtain ⟨i,hi⟩ := hb
    intro b
    let k : Binary p m := fun l j => if i = l then b j / d (e.symm (.inl i)) else 0
    refine ⟨k,fun h => ?_⟩
    funext j
    simp only [syndrome, k, Pi.add_apply, mul_add, sum_add_distrib, mul_ite, mul_zero,
      sum_ite_eq, mem_univ, ite_true, mul_div_cancel₀ _ hi, add_assoc]
  · push Not at hb
    obtain ⟨i,hi⟩ := hd
    obtain ⟨k,rfl⟩ := e.symm.surjective i
    rcases k with i | j
    · exact (hi (hb i)).elim
    apply le_trans _ (((Hash.flat (Binary p m)).E_const 0).le.trans (by positivity))
      -- the projection is inconsistent, hence there is no collision
    apply Law.E_mono
    intro h
    split
    · next he => exact (hi (by simpa [syndrome,hb] using congrFun he j)).elim
    · exact le_rfl
