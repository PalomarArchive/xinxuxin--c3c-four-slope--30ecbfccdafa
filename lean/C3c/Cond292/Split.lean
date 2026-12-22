module

public import C3c.Cond292.Binary
public import C3c.Cond292.Projection
public import C3c.Cond292.Product
public import C3c.Cond292.Side

@[expose] public section

/-! Simultaneous mod-two, mod-four, mod-five projection. -/
noncomputable section
open Real Finset
open scoped Classical
namespace Cond292.Mixed.Split

def P (i : Letter) := (D i : ZMod 4)

set_option maxHeartbeats 3000000 in
lemma HP : 7329843917643921993/10^19 ≤ table.H P := by
  have he : counts P =
      ![6624443173298477, 6624443173298477, 6624443173298477, 6624443173298477,
        6624443173298477, 6624443173298477, 993375556826701523, 993375556826701523,
        993375556826701523, 993375556826701523, 6624443173298477, 6624443173298477,
        6624443173298477, 6624443173298477, 993375556826701523, 993375556826701523] := by
    funext i
    fin_cases i <;> decide
  rw [table_H,he]
  norm_num [Fin.sum_univ_succ,weight,den]
  linarith only [mass6624443173298477.2, mass993375556826701523.2]

abbrev Out (p m l : ℕ) := Hash.Tag 2 p × Hash.Tag 4 m × Hash.Tag 5 l
abbrev Mat (n p m l : ℕ) := Binary p m × Matrix n l
def draw (n p m l : ℕ) := (Hash.flat (Binary p m)).pair (Hash.flat (Matrix n l))
def twoProb (m : ℕ) := (Fintype.card (Hash.Tag 2 m) : ℝ)⁻¹

variable {n p m l : ℕ} (e : Layout n p m)

def project (h : Mat n p m l) : Vec n →+ Out p m l where
  toFun v := (first e v, check e h.1 v, Hash.linear h.2 v)
  map_zero' := by ext <;> simp [first,head,check,tail,Hash.linear]
  map_add' v w := by
    ext <;> simp [first,head,check,tail,Hash.linear,add_mul,sum_add_distrib]
    abel

def read (f : Letter → ℤ) (h : Mat n p m l) (i : Word n) := project e h (f ∘ i)
def both (h : Mat n p m l) (i : Word n) := (read e A h i, read e B h i)

lemma read_parity (f : Letter → ℤ) (h : Mat n p m l) {i j : Word n}
    (he : read e f h j = read e f h i) (k) : (f (j k) : ZMod 2) = f (i k) :=
  parity e h.1 (v := f ∘ j) (w := f ∘ i) (congrArg Prod.fst he)
    (congrArg (fun z => z.2.1) he) k

lemma draw_mul (f : Binary p m → ℝ) (g : Matrix n l → ℝ) :
    (draw n p m l).E (fun h => f h.1 * g h.2) =
      (Hash.flat (Binary p m)).E f * (Hash.flat (Matrix n l)).E g := by
  simp only [Law.E, draw, Law.pair, Fintype.sum_prod_type]
  rw [sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

lemma five_le {Y : Type} (Z : Mat n p m l → Word n → Y) (i j : Word n)
    (f : Letter → ℤ) (hd : ∃ k, (f (j k) : ZMod 5) ≠ f (i k))
    (hf : ∀ h, Z h j = Z h i → read e f h j = read e f h i) :
    ((draw n p m l).E fun h => if Z h j = Z h i then 1 else 0) ≤ prob l := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let g (h : Matrix n l) : ℝ := if Hash.linear h (f ∘ j) = Hash.linear h (f ∘ i) then 1 else 0
  have he := draw_mul (p := p) (m := m) (fun _ => 1) g
  rw [Law.E_const,one_mul] at he
  apply le_trans _ (he.trans (Hash.collision (p := 5) (y := f ∘ j) (x := f ∘ i) hd)).le
  apply Law.E_mono
  intro h
  split
  · next hh =>
    have hh' : Hash.linear h.2 (f ∘ j) = Hash.linear h.2 (f ∘ i) :=
      congrArg (fun y => y.2.2) (hf h hh)
    simp [g,hh']
  · unfold g; split <;> norm_num

lemma split_le (i j : Word n) (hf : F ∘ j = F ∘ i) (hp : P ∘ j ≠ P ∘ i)
    (hd : ∃ k, (D (j k) : ZMod 5) ≠ D (i k)) :
    ((draw n p m l).E fun h => if read e D h j = read e D h i then 1 else 0) ≤
      twoProb m * prob l := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let d := diff (D ∘ j) (D ∘ i)
  have hf' (k) : (D (j k) : ZMod 2) = D (i k) := congrFun hf k
  have hn : ∃ k, d k ≠ 0 := by
    by_contra! hn
    apply hp
    funext k
    apply recover
    · simp only [Function.comp_apply,P,map_intCast,hf']
    · exact sub_eq_zero.mp (hn k)
  let f (h : Binary p m) : ℝ := if syndrome e h d = 0 then 1 else 0
  let g (h : Matrix n l) : ℝ := if Hash.linear h (D ∘ j) = Hash.linear h (D ∘ i) then 1 else 0
  have hs : (Hash.flat (Binary p m)).E f ≤ twoProb m := syndrome_prob e hn
  have hg : (Hash.flat (Matrix n l)).E g = prob l :=
    Hash.collision (p := 5) (y := D ∘ j) (x := D ∘ i) hd
  have he := draw_mul f g
  rw [hg] at he
  apply le_trans _ (he.le.trans (mul_le_mul_of_nonneg_right hs (by unfold prob; positivity)))
  apply Law.E_mono
  intro h
  split
  · next hh =>
    have hh' : Hash.linear h.2 (D ∘ j) = Hash.linear h.2 (D ∘ i) := congrArg (fun y => y.2.2) hh
    have hk : syndrome e h.1 d = 0 := syndrome_zero e h.1 (v := D ∘ j) (w := D ∘ i) hf'
      (congrArg (fun y => y.2.1) hh)
    simp [f,g,hk,hh']
  · unfold f g; split <;> split <;> norm_num

lemma separateD :
    (draw n p m l).TwoRates (fun i => D ∘ i) (fun i => F ∘ i) (fun i => P ∘ i)
      (read e D) (twoProb m * prob l) (prob l) := by
  intro i j hij
  split
  · next hf =>
    have hd : ∃ k, (D (j k) : ZMod 5) ≠ D (i k) := by
      by_contra! he
      exact hij (funext fun k => target_separation _ _ (congrFun hf k) (he k))
    split
    · exact five_le e _ _ _ D hd (fun _ he => he)
    · next hp =>
      refine le_trans ?_ (split_le (l := l) e i j hf hp hd)
      apply Law.E_mono
      intro h
      by_cases he : read e D h j = read e D h i <;> simp [he]
  · next hf =>
    apply le_trans _ ((draw n p m l).E_const 0).le
    apply Law.E_mono
    intro h
    split
    · next he => exact (hf (funext (read_parity e D h he))).elim
    · exact le_rfl

lemma separateJ :
    (draw n p m l).SeparatesWith (fun i => J ∘ i) (fun i => C ∘ i)
      (both e) (prob l) := by
  intro i j hij
  split
  · next hf =>
    by_cases ha : ∃ k, (A (j k) : ZMod 5) ≠ A (i k)
    · exact five_le e _ _ _ A ha (fun _ he => congrArg Prod.fst he)
    push Not at ha
    apply five_le e _ _ _ B _ (fun _ he => congrArg Prod.snd he)
    by_contra! hb
    exact hij (funext fun k => joint_separation _ _ (congrFun hf k) (ha k) (hb k))
  · next hf =>
    apply le_trans _ ((draw n p m l).E_const 0).le
    apply Law.E_mono
    intro h
    split
    · next he =>
      exact (hf (funext fun k => Prod.ext (read_parity e A h (congrArg Prod.fst he) k)
        (read_parity e B h (congrArg Prod.snd he) k))).elim
    · exact le_rfl

end Cond292.Mixed.Split
