module

public import C3c.Lower.Decode
public import C3c.Lower.Sample

@[expose] public section
/-! Collision estimates on typical strings. For fixed b the target is
determined by E. In the equal-parity case E mod 2 and i recover w. Thus
the pair of correction strings (i,j) indexes *both* small candidate sets. -/

noncomputable section
namespace C3c.Lower.Mixed
open Proj Finset Amp
abbrev Word (n : ℕ) := Fin n → Sample
def delta (p : Sample) := da p - 2*db p

theorem sample_checks : ∀ p ∈ fairTable,
    (bit p = 0 ∨ bit p = 1) ∧ (other p = 0 ∨ other p = 1) ∧
    da p % 2 = bit p ∧ db p % 2 = other p ∧ delta p % 2 = bit p ∧
    (da p+db p) % 2 = wa p := by decide +kernel

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem sample_pairs : ∀ p ∈ fairTable, ∀ q ∈ fairTable,
    (bit p = bit q → ea p = ea q → delta p = delta q) ∧
    (ia p = ia q → ja p = ja q → ea p % 2 = ea q % 2 → ea p = ea q) ∧
    (bit p = bit q → other p = other q → ia p = ia q → ja p = ja q → p = q) ∧
    (bit p = bit q → delta p % 5 = delta q % 5 → ea p = ea q) ∧
    (bit p = bit q → other p = other q → da p % 5 = da q % 5 → db p % 5 = db q % 5 → p = q) ∧
    (bit p = bit q → (delta p-delta q)/2 % 2 = 0 → ea p % 2 = ea q % 2) := by
  decide +kernel

open scoped Classical
variable {d m l r n : ℕ}
def Valid (p : Word n) := ∀ i, p i ∈ fairTable
def corrections (p : Word n) := (read ia p,read ja p)
def ep (p : Word n) := fun i => ea (p i) % 2

def output (r : ℕ) (M : Mat d m l) (p : Word (d+m)) :=
  project r M (read delta p)
def inputs (r : ℕ) (M : Mat d m l) (p : Word (d+m)) :=
  (project r M (read da p),project r M (read db p))

theorem target_bit (M : Mat d m l) {p q : Word (d+m)} (hp : Valid p) (hq : Valid q)
    (he : output r M p = output r M q) : read bit p = read bit q := by
  have h := recover_parity (v := read delta p) (w := read delta q) M he
  funext i
  have h' : delta (p i) % 2 = delta (q i) % 2 :=
    (ZMod.intCast_eq_intCast_iff' _ _ 2).mp (congrFun h i)
  rw [(sample_checks _ (hp i)).2.2.2.2.1,(sample_checks _ (hq i)).2.2.2.2.1] at h'
  exact h'

theorem input_bits (M : Mat d m l) {p q : Word (d+m)} (hp : Valid p) (hq : Valid q)
    (he : inputs r M p = inputs r M q) :
    read bit p = read bit q ∧ read other p = read other q := by
  obtain ⟨ha,hb⟩ := Prod.mk.inj he
  have h := recover_parity (v := read da p) (w := read da q) M ha
  have h' := recover_parity (v := read db p) (w := read db q) M hb
  constructor
  · funext i
    have hh : da (p i) % 2 = da (q i) % 2 :=
      (ZMod.intCast_eq_intCast_iff' _ _ 2).mp (congrFun h i)
    rw [(sample_checks _ (hp i)).2.2.1,(sample_checks _ (hq i)).2.2.1] at hh
    exact hh
  · funext i
    have hh : db (p i) % 2 = db (q i) % 2 :=
      (ZMod.intCast_eq_intCast_iff' _ _ 2).mp (congrFun h' i)
    rw [(sample_checks _ (hp i)).2.2.2.1,(sample_checks _ (hq i)).2.2.2.1] at hh
    exact hh

theorem input_unique {p q : Word n} (hp : Valid p) (hq : Valid q)
    (hb : read bit p = read bit q) (hy : read other p = read other q)
    (hc : corrections p = corrections q) : p = q := by
  obtain ⟨hi,hj⟩ := Prod.mk.inj hc
  funext i
  exact (sample_pairs _ (hp i) _ (hq i)).2.2.1 (congrFun hb i) (congrFun hy i)
    (congrFun hi i) (congrFun hj i)

theorem target_unique {p q : Word n} (hp : Valid p) (hq : Valid q)
    (hb : read bit p = read bit q) (he : read ea p = read ea q) :
    read delta p = read delta q := by
  funext i
  exact (sample_pairs _ (hp i) _ (hq i)).1 (congrFun hb i) (congrFun he i)

theorem target_mod5 {p q : Word n} (hp : Valid p) (hq : Valid q)
    (hb : read bit p = read bit q) (hne : read msg p ≠ read msg q) :
    ∃ i, ((read delta p - read delta q) i : ZMod 5) ≠ 0 := by
  by_contra! h
  apply hne
  funext i
  have he : delta (p i) % 5 = delta (q i) % 5 :=
    (ZMod.intCast_eq_intCast_iff' _ _ 5).mp (sub_eq_zero.mp (by
      rw [← Int.cast_sub]; exact h i))
  exact Prod.ext (congrFun hb i) ((sample_pairs _ (hp i) _ (hq i)).2.2.2.1 (congrFun hb i) he)

theorem input_mod5 {p q : Word n} (hp : Valid p) (hq : Valid q)
    (hb : read bit p = read bit q) (hy : read other p = read other q) (hne : p ≠ q) :
    (∃ i, ((read da p - read da q) i : ZMod 5) ≠ 0) ∨
    (∃ i, ((read db p - read db q) i : ZMod 5) ≠ 0) := by
  by_contra! h
  apply hne
  funext i
  exact (sample_pairs _ (hp i) _ (hq i)).2.2.2.2.1 (congrFun hb i) (congrFun hy i)
    ((ZMod.intCast_eq_intCast_iff' _ _ 5).mp (sub_eq_zero.mp (by
      rw [← Int.cast_sub]; exact h.1 i)))
    ((ZMod.intCast_eq_intCast_iff' _ _ 5).mp (sub_eq_zero.mp (by
      rw [← Int.cast_sub]; exact h.2 i)))

theorem target_half {p q : Word n} (hp : Valid p) (hq : Valid q)
    (hb : read bit p = read bit q) (hne : ep p ≠ ep q) :
    ∃ z : Vec n, (∀ i, read delta p i - read delta q i = 2*z i) ∧
      ∃ i, (z i : ZMod 2) ≠ 0 := by
  refine ⟨fun i => (delta (p i)-delta (q i))/2,?_,?_⟩
  · intro i
    have h₁ := (sample_checks _ (hp i)).2.2.2.2.1
    have h₂ := (sample_checks _ (hq i)).2.2.2.2.1
    have he : bit (p i) = bit (q i) := congrFun hb i
    change delta (p i) - delta (q i) = 2*((delta (p i)-delta (q i))/2)
    omega
  · by_contra! h
    apply hne
    funext i
    have he := (ZMod.intCast_eq_intCast_iff' ((delta (p i)-delta (q i))/2) 0 2).mp
      (by rw [Int.cast_zero]; exact h i)
    exact (sample_pairs _ (hp i) _ (hq i)).2.2.2.2.2 (congrFun hb i) (by simpa using he)

theorem joint_collisions (s : Finset (Word (d+m))) (hs : ∀ i ∈ s, Valid i)
    (i : Word (d+m)) (hi : i ∈ s) :
    event (matrices d m l) (conflict s id (inputs r) i) ≤
      (s.image corrections).card * (1/(5:ℝ)^l) := by
  let t := s.filter (fun j => j ≠ i ∧ read bit j = read bit i ∧ read other j = read other i)
  let P := fun j (M : Mat d m l) => inputs r M j = inputs r M i
  refine le_trans (event_mono _ (Q := fun M => ∃ j ∈ t, P j M) ?_)
    ((union_labels _ t corrections P (q := 1/(5:ℝ)^l) ?_ ?_).trans ?_)
  · rintro M ⟨j,hj,hne,he⟩
    exact ⟨j,mem_filter.mpr ⟨hj,hne,input_bits M (hs _ hj) (hs _ hi) he⟩,he⟩
  · intro j hj
    obtain ⟨hj,hne,hb,hy⟩ := mem_filter.mp hj
    rcases input_mod5 (hs _ hj) (hs _ hi) hb hy hne with h|h
    · exact (event_mono _ (fun M e => (Prod.mk.inj (show inputs r M j = inputs r M i from e)).1)).trans
        (five_collision (r := r) (v := read da j) (w := read da i) h)
    · exact (event_mono _ (fun M e => (Prod.mk.inj (show inputs r M j = inputs r M i from e)).2)).trans
        (five_collision (r := r) (v := read db j) (w := read db i) h)
  · intro j hj k hk hc
    obtain ⟨hj,_,hb,hy⟩ := mem_filter.mp hj
    obtain ⟨hk,_,hb',hy'⟩ := mem_filter.mp hk
    rw [input_unique (hs _ hj) (hs _ hk) (hb.trans hb'.symm) (hy.trans hy'.symm) hc]
    exact fun _ => id
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (image_mono _ (filter_subset _ _)))) (by positivity)

theorem target_collisions (s : Finset (Word (d+m))) (hs : ∀ i ∈ s, Valid i)
    (i : Word (d+m)) (hi : i ∈ s) :
    event (matrices d m l) (conflict s (read msg) (output r) i) ≤
      (s.image corrections).card * (1/(5:ℝ)^l) +
      (s.image (read ea)).card * (1/(2:ℝ)^m * (1/(5:ℝ)^l)) := by
  let t := s.filter (fun j => read msg j ≠ read msg i ∧ read bit j = read bit i ∧ ep j = ep i)
  let u := s.filter (fun j => read msg j ≠ read msg i ∧ read bit j = read bit i ∧ ep j ≠ ep i)
  let P := fun j (M : Mat d m l) => output r M j = output r M i
  refine le_trans (event_mono _ ?_) ((event_or _ (fun M => ∃ j ∈ t, P j M)
    (fun M => ∃ j ∈ u, P j M)).trans (add_le_add ?_ ?_))
  · rintro M ⟨j,hj,hne,he⟩
    have hb := target_bit M (hs _ hj) (hs _ hi) he
    by_cases h : ep j = ep i
    · exact Or.inl ⟨j,mem_filter.mpr ⟨hj,hne,hb,h⟩,he⟩
    · exact Or.inr ⟨j,mem_filter.mpr ⟨hj,hne,hb,h⟩,he⟩
  · refine (union_labels _ t corrections P (q := 1/(5:ℝ)^l) ?_ ?_).trans ?_
    · intro j hj
      obtain ⟨hj,hne,hb,_⟩ := mem_filter.mp hj
      exact five_collision (r := r) (v := read delta j) (w := read delta i)
        (target_mod5 (hs _ hj) (hs _ hi) hb hne)
    · intro j hj k hk hc M
      obtain ⟨hj,_,hb,he⟩ := mem_filter.mp hj
      obtain ⟨hk,_,hb',he'⟩ := mem_filter.mp hk
      obtain ⟨hi',hj'⟩ := Prod.mk.inj hc
      have h : read ea j = read ea k := by
        funext a
        exact (sample_pairs _ (hs _ hj a) _ (hs _ hk a)).2.1
          (congrFun hi' a) (congrFun hj' a) (congrFun (he.trans he'.symm) a)
      unfold P output
      rw [target_unique (hs _ hj) (hs _ hk) (hb.trans hb'.symm) h]
      exact id
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (card_le_card (image_mono _ (filter_subset _ _)))) (by positivity)
  · refine (union_labels _ u (read ea) P (q := 1/(2:ℝ)^m * (1/(5:ℝ)^l)) ?_ ?_).trans ?_
    · intro j hj
      obtain ⟨hj,hne,hb,hep⟩ := mem_filter.mp hj
      obtain ⟨z,he,hz⟩ := target_half (hs _ hj) (hs _ hi) hb hep
      exact both_collision (r := r) (v := read delta j) (w := read delta i) (z := z)
        he (target_mod5 (hs _ hj) (hs _ hi) hb hne) hz
    · intro j hj k hk hc M
      obtain ⟨hj,_,hb,_⟩ := mem_filter.mp hj
      obtain ⟨hk,_,hb',_⟩ := mem_filter.mp hk
      unfold P output
      rw [target_unique (hs _ hj) (hs _ hk) (hb.trans hb'.symm) hc]
      exact id
    · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        (card_le_card (image_mono _ (filter_subset _ _)))) (by positivity)

end C3c.Lower.Mixed
