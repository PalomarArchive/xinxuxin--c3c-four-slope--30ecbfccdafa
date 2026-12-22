module

public import C3c.Lower.MixedCollision

@[expose] public section
/-! The individual inputs have the same small collision bound as the
joint input. Only their direct entropy upper bounds are needed in Theorem 1.1. -/
noncomputable section
namespace C3c.Lower.Mixed
open Proj Finset Amp

def axis (b : Bool) := if b then da else db

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
theorem axis_pairs : ∀ b : Bool, ∀ p ∈ fairTable, ∀ q ∈ fairTable,
    axis b p % 2 = axis b q % 2 →
    (ia p = ia q → ja p = ja q → axis b p = axis b q) ∧
    (axis b p % 5 = axis b q % 5 → axis b p = axis b q) := by decide +kernel

open scoped Classical
variable {d m l r : ℕ}

theorem axis_collisions (s : Finset (Word (d+m))) (hs : ∀ i ∈ s, Valid i)
    (i : Word (d+m)) (hi : i ∈ s) (b : Bool) :
    event (matrices d m l) (conflict s (read (axis b))
      (fun M j => project r M (read (axis b) j)) i) ≤
      (s.image corrections).card * (1/(5:ℝ)^l) := by
  let v := read (n := d+m) (axis b)
  let t := s.filter (fun j => v j ≠ v i ∧ Proj.parity (v j) = Proj.parity (v i))
  let P := fun j (M : Mat d m l) => project r M (v j) = project r M (v i)
  refine le_trans (event_mono _ (Q := fun M => ∃ j ∈ t, P j M) ?_)
    ((union_labels _ t corrections P (q := 1/(5:ℝ)^l) ?_ ?_).trans ?_)
  · rintro M ⟨j,hj,hne,he⟩
    exact ⟨j,mem_filter.mpr ⟨hj,hne,recover_parity M he⟩,he⟩
  · intro j hj
    obtain ⟨hj,hne,hp⟩ := mem_filter.mp hj
    apply five_collision (v := v j) (w := v i)
    by_contra! h
    apply hne
    funext a
    apply (axis_pairs b _ (hs _ hj a) _ (hs _ hi a)
      ((ZMod.intCast_eq_intCast_iff' _ _ 2).mp (congrFun hp a))).2
    apply (ZMod.intCast_eq_intCast_iff' _ _ 5).mp
    exact sub_eq_zero.mp (by rw [← Int.cast_sub]; exact h a)
  · intro j hj k hk hc M
    obtain ⟨hj,_,hp⟩ := mem_filter.mp hj
    obtain ⟨hk,_,hp'⟩ := mem_filter.mp hk
    obtain ⟨ha,hb⟩ := Prod.mk.inj hc
    have he : v j = v k := by
      funext a
      exact (axis_pairs b _ (hs _ hj a) _ (hs _ hk a)
        ((ZMod.intCast_eq_intCast_iff' _ _ 2).mp (congrFun (hp.trans hp'.symm) a))).1
        (congrFun ha a) (congrFun hb a)
    unfold P
    rw [he]
    exact id
  · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (card_le_card (image_mono _ (filter_subset _ _)))) (by positivity)

end C3c.Lower.Mixed
