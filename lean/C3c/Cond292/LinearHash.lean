module

public import C3c.Cond292.Selection
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! A single random linear map on integer strings, reduced modulo a prime.
Translation of the matrix gives the exact one-pair collision probability. -/
noncomputable section
open Finset
open scoped Classical
namespace Cond292.Hash

variable {H B : Type} [Fintype H] [AddCommGroup H] [Fintype B] [AddCommGroup B]

def flat (H : Type) [Fintype H] [Nonempty H] : Law H where
  w _ := (Fintype.card H : ℝ)⁻¹
  pos _ := by positivity
  total := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]

lemma balanced (f : H → B) (h : ∀ b, ∃ k, ∀ a, f (a+k) = f a + b) :
    ((flat H).E fun a => if f a = 0 then 1 else 0) = (Fintype.card B : ℝ)⁻¹ := by
  let g (b : B) (a : H) : ℝ := if f a = b then 1 else 0
  have he (b : B) : (flat H).E (g b) = (flat H).E (g 0) := by
    obtain ⟨k, hk⟩ := h b
    symm
    apply Fintype.sum_equiv (Equiv.addRight k)
    intro a
    simp [g, flat, hk]
  have hh := (flat H).E_sum univ g
  simp only [he, sum_const, card_univ, nsmul_eq_mul] at hh
  have hs (a : H) : ∑ b, g b a = 1 := by simp [g]
  rw [show (fun a => ∑ b, g b a) = fun _ => 1 from funext hs, Law.E_const] at hh
  change (flat H).E (g 0) = _
  apply mul_left_cancel₀ (show (Fintype.card B:ℝ) ≠ 0 by positivity)
  rw [← hh, mul_inv_cancel₀ (by positivity)]

variable {n a p : ℕ}
abbrev Tag (p a : ℕ) := Fin a → ZMod p
abbrev Matrix (p n a : ℕ) := Fin n → Tag p a

def linear (h : Matrix p n a) (x : Vec n) : Tag p a :=
  fun j => ∑ i, (x i : ZMod p) * h i j

def separates (p : ℕ) (s : Finset (Vec n)) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, y ≠ x → ∃ i, (y i : ZMod p) ≠ x i

variable [Fact p.Prime]

lemma collision {x y : Vec n} (hne : ∃ i, (y i : ZMod p) ≠ x i) :
    ((flat (Matrix p n a)).E fun h => if linear h y = linear h x then 1 else 0) =
      (Fintype.card (Tag p a) : ℝ)⁻¹ := by
  let f : Matrix p n a → Tag p a := fun h => linear h y - linear h x
  have hs (b : Tag p a) : ∃ k, ∀ h, f (h+k) = f h + b := by
    obtain ⟨i, hi⟩ := hne
    let k : Matrix p n a := fun l j =>
      if i = l then b j / ((y i : ZMod p) - x i) else 0
    have hk : f k = b := by
      ext j
      simp only [f, linear, Pi.sub_apply, k, mul_ite, mul_zero, sum_ite_eq, mem_univ,
        ite_true, ← sub_mul]
      exact mul_div_cancel₀ _ (sub_ne_zero.mpr hi)
    refine ⟨k, fun h => ?_⟩
    rw [← hk]
    ext j
    simp only [f, linear, Pi.sub_apply, Pi.add_apply, mul_add, sum_add_distrib]
    abel
  refine Eq.trans ?_ (balanced f hs)
  apply congrArg (flat (Matrix p n a)).E
  funext h
  by_cases he : linear h y = linear h x <;> simp [f, sub_eq_zero, he]

variable {I : Type} (S T : I → Vec n)

def tests : Fin 4 → I → Vec n := ![S, T, S + T, S - T]
def tags (h : Matrix p n a) (i : I) := (linear h (S i), linear h (T i))

lemma compatible (h : Matrix p n a) (i j : I) (he : tags S T h i = tags S T h j)
    (r : Fin 4) : linear h (tests S T r i) = linear h (tests S T r j) := by
  obtain ⟨hs,ht⟩ := Prod.mk.inj he
  fin_cases r
  · exact hs
  · exact ht
  · ext k
    simpa [tests, linear, add_mul, sum_add_distrib] using
      congrArg₂ (· + ·) (congrFun hs k) (congrFun ht k)
  · ext k
    simpa [tests, linear, sub_mul, sum_sub_distrib] using
      congrArg₂ (· - ·) (congrFun hs k) (congrFun ht k)

variable [Fintype I]

lemma sparse_tags (hj : Function.Injective (fun i => (S i, T i)))
    (hsep : ∀ r, separates p (univ.image (tests S T r))) :
    sparse (flat (Matrix p n a)) (tags S T) univ (Fintype.card (Tag p a) : ℝ)⁻¹ := by
  intro i hi j hj' hji
  have aux (r : Fin 4) (hr : tests S T r j ≠ tests S T r i) := hsep r _ (mem_image_of_mem _ hi)
      _ (mem_image_of_mem _ hj') hr
  by_cases hs : S j = S i
  · have ht : T j ≠ T i := fun h => hji (hj (Prod.ext hs h))
    apply le_trans _ (collision (a := a) (aux 1 ht)).le
    apply Law.E_mono
    intro h
    split
    · next he => simp [compatible S T h j i he 1]
    · split <;> norm_num
  · apply le_trans _ (collision (a := a) (aux 0 hs)).le
    apply Law.E_mono
    intro h
    split
    · next he => simp [compatible S T h j i he 0]
    · split <;> norm_num

/-- Finite hash step with a concrete common matrix. Q is the number of tags. -/
theorem common (t : Fin 4) (k : ℕ) (K V : ℝ)
    (hj : Function.Injective (fun i => (S i, T i)))
    (hsep : ∀ r, separates p (univ.image (tests S T r)))
    (hk : 0 < K) (hv : 0 < V) (hk' : 0 < k)
    (hs : 2*k*(Fintype.card (Tag p a))^2 ≤ Fintype.card I)
    (hD : ∀ i, (fiber (S - 2 • T) i).card * (Fintype.card (Tag p a):ℝ)⁻¹ ≤ 1/8)
    (hU : ∀ i, (fiber (tests S T t) i).card * (Fintype.card (Tag p a):ℝ)⁻¹ ≤ K/16)
    (hV : ∀ r, (univ.image (tests S T r)).card * (Fintype.card (Tag p a):ℝ)⁻¹ ≤ V/16) :
    ∃ (h : Matrix p n a), ∃ b s, (∀ i ∈ s, tags S T h i = b) ∧
      Selected (S - 2 • T) (tests S T) t k K V s := by
  have eq (r) : @Finset.image I (Vec n) (fun x y => Classical.propDecidable (x = y)) (tests S T r) univ =
      univ.image (tests S T r) := by congr 1; exact Subsingleton.elim _ _
  apply select (flat (Matrix p n a)) _ _ _ (tags S T) linear (compatible S T)
    (by positivity) hk hv (sparse_tags S T hj hsep) _ hD hU _ k _ hk'
  · intro r i hi j hj hji
    rw [eq r] at hi hj
    have he := collision (a := a) (hsep r i hi j hj hji)
    exact le_trans (le_of_eq (by
      apply congrArg (flat (Matrix p n a)).E
      funext h
      by_cases e : linear h j = linear h i <;> simp [e])) he.le
  · intro r
    rw [eq]
    exact hV r
  · simpa only [Fintype.card_prod, sq] using hs

end Cond292.Hash
