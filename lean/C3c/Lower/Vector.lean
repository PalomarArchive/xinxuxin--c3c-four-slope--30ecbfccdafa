module

public import C3c.Lower.Amplification
public import C3c.Lower.Normalize

@[expose] public section
/-! Transfer a strict margin for integer vector observations to the two
integer exponents. Only the target and joint need lossless encoding. -/
noncomputable section
namespace C3c
open Finset
open scoped Classical
variable {α β δ : Type*}

def Law.push (μ : Law α) (f : α → β) : Law β where
  support := μ.support.image f
  mass := μ.prob f
  positive _ hb := μ.prob_pos _ hb
  outside b hb := by
    have he : (μ.support.filter fun i => f i = b) = ∅ := by
      ext i
      simp only [mem_filter, notMem_empty, iff_false]
      exact fun hi => hb (mem_image.mpr ⟨i,hi⟩)
    rw [Law.prob, he, sum_empty]
  total := μ.prob_total _

theorem Law.H_push (μ : Law α) (f : α → β) (g : β → δ) :
    H (μ.push f) g = H μ (fun a => g (f a)) :=
  (μ.H_precomp (μ.push f) f (μ.avg_image f) g).symm

namespace Lower.Amp
open Noise

theorem vector_encoding {ι : Type*} [Fintype ι] (s : Finset (ι → ℤ)) :
    ∃ f : (ι → ℤ) →+ ℤ, Set.InjOn f ↑s := by
  let e := Fintype.equivFin ι
  let r : (ι → ℤ) →+ (Fin (Fintype.card ι) → ℤ) :=
    ⟨⟨fun x i => x (e.symm i), rfl⟩,fun _ _ => rfl⟩
  obtain ⟨b,_,hb⟩ := exists_encoding (s.image r)
  refine ⟨(encoding b _).comp r,?_⟩
  intro x hx y hy he
  have he' : r x = r y := hb (mem_image_of_mem r hx) (mem_image_of_mem r hy) he
  funext i
  have h := congrFun he' (e i)
  change x (e.symm (e i)) = y (e.symm (e i)) at h
  simpa using h

variable {ι : Type*} [Fintype ι]

def testVec (F : Test) (s t : ι → ℤ) := fun i => F.apply (s i,t i)

omit [Fintype ι] in
theorem test_map (f : (ι → ℤ) →+ ℤ) (s t : ι → ℤ) (F : Test) :
    F.apply (f s,f t) = f (testVec F s t) := by
  cases F
  · rfl
  · rfl
  · exact (map_add f s t).symm
  · exact (map_sub f s t).symm

theorem amplify_vectors (μ : Law α) (S T : α → ι → ℤ) {c : ℝ}
    (hc : 1 < c) (hc' : c < 2)
    (h : ∀ F : Test, c * H μ (fun i => testVec F (S i) (T i)) <
      (2-c)*H μ (fun i => S i - 2 • T i) + (c-1)*H μ (fun i => (S i,T i))) :
    SetBound c := by
  let Z := fun i => S i - 2 • T i
  obtain ⟨f,hf⟩ := vector_encoding
    (μ.support.image S ∪ μ.support.image T ∪ μ.support.image Z)
  let P := fun i => (f (S i),f (T i))
  let ν := μ.push P
  have hm (F : Test) : H ν F.apply ≤ H μ (fun i => testVec F (S i) (T i)) := by
    unfold ν
    rw [Law.H_push]
    apply μ.H_mono
    intro i _ j _ he
    unfold P
    rw [test_map, test_map, he]
  have hd : H μ Z ≤ H ν D := by
    unfold ν
    rw [Law.H_push]
    apply μ.H_mono
    intro i hi j hj he
    have hZ (i) : D (P i) = f (Z i) := by simp [D,P,Z,two_smul,two_mul]
    rw [hZ,hZ] at he
    exact hf (mem_union_right _ (mem_image_of_mem _ hi))
      (mem_union_right _ (mem_image_of_mem _ hj)) he
  have hj : H μ (fun i => (S i,T i)) ≤ entropy ν := by
    rw [← ν.H_id]
    unfold ν
    rw [Law.H_push]
    apply μ.H_mono
    intro i hi j hj he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj (show P i = P j from he)
    have hs (i) (hi : i ∈ μ.support) :=
      mem_union_left (μ.support.image Z)
        (mem_union_left (μ.support.image T) (mem_image_of_mem S hi))
    have ht (i) (hi : i ∈ μ.support) :=
      mem_union_left (μ.support.image Z)
        (mem_union_right (μ.support.image S) (mem_image_of_mem T hi))
    exact Prod.ext (hf (hs _ hi) (hs _ hj) h₁) (hf (ht _ hi) (ht _ hj) h₂)
  let M := max (max (H ν Test.s.apply) (H ν Test.t.apply))
    (max (H ν Test.plus.apply) (H ν Test.minus.apply))
  have hM : ∀ F : Test, H ν F.apply ≤ M := by
    intro F
    cases F
    · exact le_max_of_le_left (le_max_left _ _)
    · exact le_max_of_le_left (le_max_right _ _)
    · exact le_max_of_le_right (le_max_left _ _)
    · exact le_max_of_le_right (le_max_right _ _)
  have hp : entropy ν ≤ 2*M := by
    rw [← ν.H_id]
    exact (ν.H_pair_le Test.s.apply Test.t.apply).trans (by linarith [hM .s,hM .t])
  have hm' (F : Test) : c * H ν F.apply < (2-c)*H ν D + (c-1)*entropy ν :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hm F) (by linarith))
      ((h F).trans_le (add_le_add (mul_le_mul_of_nonneg_left hd (by linarith))
        (mul_le_mul_of_nonneg_left hj (by linarith))))
  have h' : c*M < (2-c)*H ν D + (c-1)*entropy ν := by
    simp only [M,mul_max_of_nonneg _ _ (by linarith : 0 ≤ c), max_lt_iff]
    exact ⟨⟨hm' .s,hm' .t⟩,hm' .plus,hm' .minus⟩
  obtain ⟨h₁,h₂⟩ := margin_implies_rate hc hc' hp h'
  exact amplify ν (by linarith) hM h₁ h₂

end Lower.Amp
end C3c
