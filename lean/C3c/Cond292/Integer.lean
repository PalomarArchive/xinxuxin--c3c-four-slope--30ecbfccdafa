module

public import C3c.Cond292.Realization

@[expose] public section

/-! Specialize finite vector observations to integers without changing the
fibres of any of the five forms. -/
noncomputable section
open Finset
namespace Cond292

variable {L : ℕ} {Ω : Type}

lemma nonvanishing (s : Finset (Vec L)) :
    ∃ f : Vec L →+ ℤ, ∀ x ∈ s, x ≠ 0 → f x ≠ 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨f,hf⟩ := ih
    by_cases h : x = 0 ∨ f x ≠ 0
    · refine ⟨f, fun y hy hne => ?_⟩
      rcases mem_insert.mp hy with rfl | hy
      · exact h.resolve_left hne
      · exact hf y hy hne
    push Not at h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h.1
    let p : Vec L →+ ℤ := ⟨⟨fun y => y i, rfl⟩, fun _ _ => rfl⟩
    obtain ⟨m,hm⟩ := (s.image (fun y => |p y|)).finite_toSet.bddAbove
    let k := |m| + 1
    refine ⟨k • f + p, fun y hy hne => ?_⟩
    rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, zsmul_eq_mul]
    rcases mem_insert.mp hy with rfl | hy
    · rw [h.2, mul_zero, zero_add]
      exact hi
    · have hu : |p y| ≤ m := hm (mem_image_of_mem _ hy)
      have hk : 0 < k := by unfold k; have := abs_nonneg m; omega
      have hb : k ≤ |k * f y| := by
        rw [abs_mul, abs_of_pos hk]
        exact le_mul_of_one_le_right hk.le (by have := abs_pos.mpr (hf y hy hne); omega)
      intro he
      rw [Int.cast_id] at he
      rw [eq_neg_of_add_eq_zero_left he, abs_neg] at hb
      have := le_abs_self m
      unfold k at hb
      omega

lemma encode (s : Finset (Vec L)) : ∃ f : Vec L →+ ℤ, Set.InjOn f s := by
  obtain ⟨f,hf⟩ := nonvanishing ((s ×ˢ s).image fun t => t.1-t.2)
  refine ⟨f,fun x hx y hy he => ?_⟩
  by_contra hn
  apply hf (x-y) (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,rfl⟩) (sub_ne_zero.mpr hn)
  rw [map_sub, he, sub_self]

lemma integer_profile [Fintype Ω] (μ : Law Ω) (S T : Ω → Vec L) :
    ∃ f : Vec L →+ ℤ, μ.profile (f ∘ S) (f ∘ T) = μ.profile S T ∧
      ∀ i j, (f ∘ S - 2 • (f ∘ T)) i = (f ∘ S - 2 • (f ∘ T)) j →
        (S-2 • T) i = (S-2 • T) j := by
  let s := ({S,T,S+T,S-T,S-2 • T} : Finset (Ω → Vec L))
  obtain ⟨f,hf⟩ := encode (s.biUnion fun U => univ.image U)
  have hi (U) (hu : U ∈ s) (i j : Ω) : (f ∘ U) i = (f ∘ U) j ↔ U i = U j :=
    ⟨hf (mem_biUnion.mpr ⟨U,hu,mem_image_of_mem U (mem_univ i)⟩)
        (mem_biUnion.mpr ⟨U,hu,mem_image_of_mem U (mem_univ j)⟩), congrArg f⟩
  have h (U) (hu : U ∈ s) := μ.H_eq (hi U hu)
  have hd : (f ∘ S) - 2 • (f ∘ T) = f ∘ (S - 2 • T) := by funext i; simp [two_smul]
  have hp : (f ∘ S) + (f ∘ T) = f ∘ (S + T) := by funext i; simp
  have hq : (f ∘ S) - (f ∘ T) = f ∘ (S - T) := by funext i; simp
  refine ⟨f, ?_, ?_⟩
  · rw [Law.profile, Law.profile, hd,hp,hq, h S (by simp [s]), h T (by simp [s]),
      h (S+T) (by simp [s]), h (S-T) (by simp [s]), h (S-2 • T) (by simp [s])]
    congr 1
    apply μ.H_eq
    intro i j
    simp only [Prod.mk.injEq, hi S (by simp [s]), hi T (by simp [s])]
  · rw [hd]
    exact fun i j => (hi _ (by simp [s]) i j).mp

end Cond292
