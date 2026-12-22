module

public import C3c.Lower.Lift
public import C3c.Lower.LinearHash

@[expose] public section
/-!
Systematic mixed projection. Use d free columns followed by m pivots.
The order-two rows K simply read the free columns, and the binary rows
L = [L₀ | I] complete them to a basis for every value of L₀. Only L₀
and the order-five matrix are sampled. The order-four collision estimate
is an inequality, since a difference supported on pivots cannot collide.
-/
noncomputable section
namespace C3c.Lower.Proj
open Finset
open scoped Classical

abbrev Vec (n : ℕ) := Fin n → ℤ
abbrev Row (n p : ℕ) := Fin n → ZMod p
abbrev Left (d m : ℕ) := Fin m → Row d 2
abbrev Right (n l : ℕ) := Fin l → Row n 5
abbrev Mat (d m l : ℕ) := Left d m × Right (d+m) l
abbrev Idx (d m l r : ℕ) := Fin d ⊕ Fin m ⊕ Fin l ⊕ Fin r

variable {d m l n r : ℕ}

def modulus : Idx d m l r → ℤ :=
  Sum.elim (fun _ => 2) (Sum.elim (fun _ => 4) (Sum.elim (fun _ => 5) (fun _ => 1)))

theorem mod_pos (i : Idx d m l r) : 0 < modulus i := by
  rcases i with (i|i|i|i) <;> norm_num [modulus]

def front (v : Vec (d+m)) (i : Fin d) := v (i.castAdd m)
def back (v : Vec (d+m)) (i : Fin m) := v (i.natAdd d)
def dot {p : ℕ} (r : Row n p) (v : Vec n) : ℤ := ∑ i, (r i).val * v i
def pivot (A : Left d m) (v : Vec (d+m)) (i : Fin m) := dot (A i) (front v) + back v i

def raw (M : Mat d m l) (v : Vec (d+m)) : Idx d m l r → ℤ :=
  Sum.elim (front v) (Sum.elim (pivot M.1 v)
    (Sum.elim (fun i => dot (M.2 i) v) (fun _ => 0)))

def project (r : ℕ) (M : Mat d m l) (v : Vec (d+m)) : Idx d m l r → ℤ :=
  Lift.reduce modulus (raw M v)

theorem canonical {α : Type*} (μ : Law α) (M : Mat d m l) (f : α → Vec (d+m)) :
    Lift.Canonical modulus μ (fun a => project r M (f a)) := by
  intro a _ i
  exact ⟨Int.emod_nonneg _ (mod_pos i).ne', Int.emod_lt_of_pos _ (mod_pos i)⟩

theorem dot_cast {p : ℕ} [Fact p.Prime] (a : Row n p) (v : Vec n) :
    (dot a v : ZMod p) = Hash.hash a v := by
  simp [dot, Hash.hash, Int.cast_sum, mul_comm]

theorem dot_linear {p : ℕ} (a : Row n p) (v w : Vec n) (s t : ℤ) :
    dot a (fun i => s*v i + t*w i) = s*dot a v + t*dot a w := by
  simp only [dot,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem raw_linear (M : Mat d m l) (v w : Vec (d+m)) (s t : ℤ) (i : Idx d m l r) :
    raw M (fun j => s*v j + t*w j) i = s*raw M v i + t*raw M w i := by
  rcases i with i | i | i | i
  · rfl
  · change dot (M.1 i) (fun j => s*front v j + t*front w j) +
      (s*back v i + t*back w i) = s*pivot M.1 v i + t*pivot M.1 w i
    rw [dot_linear]
    unfold pivot
    ring
  · exact dot_linear _ _ _ _ _
  · simp [raw]

theorem projected_linear (M : Mat d m l) (v w : Vec (d+m)) (s t : ℤ) :
    Lift.reduce modulus (fun i => s*project r M v i + t*project r M w i) =
    project r M (fun i => s*v i + t*w i) := by
  funext i
  simp only [project,Lift.reduce,raw_linear]
  rw [Int.add_emod,Int.mul_emod,Int.emod_emod,← Int.mul_emod,
    Int.mul_emod t,Int.emod_emod,← Int.mul_emod,← Int.add_emod]

def parity (v : Vec n) : Row n 2 := fun i => (v i : ZMod 2)

theorem pivot_cast (A : Left d m) (v : Vec (d+m)) (i : Fin m) :
    (pivot A v i : ZMod 2) = Hash.hash (A i) (front v) + (back v i : ZMod 2) := by
  rw [pivot,Int.cast_add,dot_cast]

theorem parity_dot {n : ℕ} {v w : Vec n} (h : parity v = parity w) (a : Row n 2) :
    Hash.hash a v = Hash.hash a w :=
  sum_congr rfl fun i _ => congrArg (· * a i) (congrFun h i)

theorem recover_parity (M : Mat d m l) {v w : Vec (d+m)}
    (h : project r M v = project r M w) : parity v = parity w := by
  have hf : parity (front v) = parity (front w) := by
    funext i
    exact (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr (congrFun h (.inl i))
  funext i
  refine Fin.addCases (fun j => congrFun hf j) (fun j => ?_) i
  have he : pivot M.1 v j % 4 = pivot M.1 w j % 4 := congrFun h (.inr (.inl j))
  have h₂ : (pivot M.1 v j : ZMod 2) = pivot M.1 w j :=
    (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr (by norm_num; omega)
  rw [pivot_cast,pivot_cast,parity_dot hf] at h₂
  exact add_left_cancel h₂

local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

def extra (M : Mat d m l) (v : Vec (d+m)) : Row m 2 × Row l 5 :=
  (fun i => ((pivot M.1 v i / 2 : ℤ) : ZMod 2), fun i => Hash.hash (M.2 i) v)

theorem determined (M : Mat d m l) {v w : Vec (d+m)}
    (h : parity v = parity w) (e : extra M v = extra M w) :
    project r M v = project r M w := by
  have h₁ : parity (front v) = parity (front w) := funext fun i => congrFun h (i.castAdd m)
  funext i
  rcases i with i | i | i | i
  · exact (ZMod.intCast_eq_intCast_iff' _ _ 2).mp (congrFun h₁ i)
  · have hs : (pivot M.1 v i : ZMod 2) = pivot M.1 w i := by
      rw [pivot_cast,pivot_cast,parity_dot h₁]
      exact congrArg (_ + ·) (congrFun h (i.natAdd d))
    have hs' := (ZMod.intCast_eq_intCast_iff' _ _ 2).mp hs
    have he := (ZMod.intCast_eq_intCast_iff' (pivot M.1 v i / 2) (pivot M.1 w i / 2) 2).mp
      (congrFun (Prod.mk.inj e).1 i)
    change pivot M.1 v i % 4 = pivot M.1 w i % 4
    norm_num at hs' he
    omega
  · apply (ZMod.intCast_eq_intCast_iff' (dot (M.2 i) v) (dot (M.2 i) w) 5).mp
    rw [dot_cast,dot_cast]
    exact congrFun (Prod.mk.inj e).2 i
  · rfl

theorem five_eq (M : Mat d m l) {v w : Vec (d+m)}
    (h : project r M v = project r M w) (i : Fin l) :
    Hash.hash (M.2 i) (v-w) = 0 := by
  rw [Hash.hash_sub,sub_eq_zero,← dot_cast,← dot_cast]
  exact (ZMod.intCast_eq_intCast_iff' _ _ 5).mpr (congrFun h (.inr (.inr (.inl i))))

theorem four_eq (M : Mat d m l) {v w z : Vec (d+m)}
    (hz : ∀ i, v i - w i = 2*z i) (h : project r M v = project r M w) (i : Fin m) :
    (pivot M.1 z i : ZMod 2) = 0 := by
  have hl : pivot M.1 v i - pivot M.1 w i = 2*pivot M.1 z i := by
    have hf (j : Fin d) : front v j - front w j = 2*front z j := hz _
    have hb : back v i - back w i = 2*back z i := hz _
    unfold pivot dot
    rw [add_sub_add_comm,mul_add,← sum_sub_distrib,mul_sum,hb]
    congr 1
    exact sum_congr rfl fun j _ => by rw [← mul_sub,hf]; ring
  have he : pivot M.1 v i % 4 = pivot M.1 w i % 4 := congrFun h (.inr (.inl i))
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  norm_num
  omega

def lawL (d m : ℕ) := (Hash.random (Row d 2)).iid (Fin m)
def lawN (n l : ℕ) := (Hash.random (Row n 5)).iid (Fin l)
def matrices (d m l : ℕ) := (lawL d m).prod (lawN (d+m) l)

def event {α : Type*} (μ : Law α) (P : α → Prop) :=
  μ.avg fun i => if P i then 1 else 0

theorem event_mono {α : Type*} (μ : Law α) {P Q : α → Prop} (h : ∀ i, P i → Q i) :
    event μ P ≤ event μ Q := by
  apply μ.avg_mono
  intro i _
  split
  · next hi => rw [ite_eq_left (h i hi)]
  · split <;> norm_num

theorem event_iid {α : Type*} (μ : Law α) (P : Fin n → α → Prop) :
    event (μ.iid (Fin n)) (fun l => ∀ i, P i (l i)) = ∏ i, event μ (P i) := by
  unfold event
  rw [← μ.avg_independent (fun i a => if P i a then 1 else 0)]
  apply Law.avg_congr
  intro p _
  simp [prod_ite_zero]

theorem event_prod {α β : Type*} (μ : Law α) (ν : Law β) (P : α → Prop) (Q : β → Prop) :
    event (μ.prod ν) (fun i => P i.1 ∧ Q i.2) = event μ P * event ν Q := by
  unfold event
  rw [← Law.avg_cross]
  apply Law.avg_congr
  intro i _
  split_ifs <;> simp_all

theorem event_hash {p : ℕ} [Fact p.Prime] (v : Vec n) (hv : ∃ i, (v i : ZMod p) ≠ 0)
    (y : ZMod p) :
    event (Hash.random (Row n p)) (fun a => Hash.hash a v = y) = 1/(p:ℝ) := by
  refine Eq.trans ?_ (Hash.hash_uniform v hv y)
  apply Law.avg_congr
  intro i _
  by_cases h : Hash.hash i v = y <;> simp [h]

theorem five_bound (v : Vec n) (hv : ∃ i, (v i : ZMod 5) ≠ 0) :
    event (lawN n l) (fun B => ∀ i, Hash.hash (B i) v = 0) = 1/(5:ℝ)^l := by
  rw [lawN, event_iid _ (fun _ a => Hash.hash a v = 0)]
  simp [event_hash v hv]

theorem four_bound (z : Vec (d+m)) (hz : ∃ i, (z i : ZMod 2) ≠ 0) :
    event (lawL d m) (fun A => ∀ i, (pivot A z i : ZMod 2) = 0) ≤ 1/(2:ℝ)^m := by
  by_cases hf : ∃ j, (front z j : ZMod 2) ≠ 0
  · let P := fun i (a : Row d 2) => Hash.hash a (front z) = -(back z i : ZMod 2)
    refine le_trans (event_mono _ (Q := fun A => ∀ i, P i (A i)) ?_) ?_
    · intro A h i
      have he := h i
      rw [pivot_cast] at he
      exact eq_neg_of_add_eq_zero_left he
    · rw [lawL,event_iid _ P]
      simp [P,event_hash (front z) hf]
  · push Not at hf
    have h (A : Left d m) : ¬∀ i, (pivot A z i : ZMod 2) = 0 := by
      intro hA
      have h0 : ∀ i, (z i : ZMod 2) = 0 := by
        intro i
        refine Fin.addCases (fun j => hf j) (fun j => ?_) i
        have hh : Hash.hash (A j) (front z) = 0 := by simp [Hash.hash,hf]
        have e := hA j
        rw [pivot_cast,hh,zero_add] at e
        exact e
      exact hz.elim fun i hi => hi (h0 i)
    simp only [event,h,↓reduceIte,Law.avg_const]
    positivity

theorem five_collision {v w : Vec (d+m)} (hv : ∃ i, ((v-w) i : ZMod 5) ≠ 0) :
    event (matrices d m l) (fun M => project r M v = project r M w) ≤ 1/(5:ℝ)^l := by
  let Q := fun B : Right (d+m) l => ∀ i, Hash.hash (B i) (v-w) = 0
  refine (event_mono _ (Q := fun M => True ∧ Q M.2) (fun M h => ⟨trivial, five_eq M h⟩)).trans ?_
  rw [matrices,event_prod _ _ (fun _ => True) Q,five_bound _ hv]
  simp [event,Law.avg_const]

theorem both_collision {v w z : Vec (d+m)}
    (he : ∀ i, v i - w i = 2*z i) (hv : ∃ i, ((v-w) i : ZMod 5) ≠ 0)
    (hz : ∃ i, (z i : ZMod 2) ≠ 0) :
    event (matrices d m l) (fun M => project r M v = project r M w) ≤
      1/(2:ℝ)^m * (1/(5:ℝ)^l) := by
  let P := fun A : Left d m => ∀ i, (pivot A z i : ZMod 2) = 0
  let Q := fun B : Right (d+m) l => ∀ i, Hash.hash (B i) (v-w) = 0
  refine (event_mono (matrices d m l) (P := fun M => project r M v = project r M w) (Q := fun M => P M.1 ∧ Q M.2)
    (fun M h => ⟨four_eq (r := r) (v := v) (w := w) (z := z) M he h, five_eq (r := r) (v := v) (w := w) M h⟩)).trans ?_
  rw [matrices,event_prod _ _ P Q,five_bound _ hv]
  exact mul_le_mul_of_nonneg_right (four_bound z hz) (by positivity)

end C3c.Lower.Proj
