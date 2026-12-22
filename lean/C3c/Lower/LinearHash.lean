module

public import C3c.Lower.Corollary
public import C3c.Lower.Hash
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
/-! Uniformity of random linear forms from finite counting. -/

noncomputable section
namespace C3c.Lower.Hash
open Finset
open scoped Classical

variable {Λ κ : Type*} [Fintype Λ] [Fintype κ] [AddCommGroup Λ] [AddCommGroup κ]

def random (Λ : Type*) [Fintype Λ] [Nonempty Λ] : Law Λ :=
  uniform univ univ_nonempty

theorem uniform_image (f : Λ →+ κ) (hf : Function.Surjective f) (y : κ) :
    (random Λ).avg (fun l => if f l = y then 1 else 0) = 1 / (Fintype.card κ : ℝ) := by
  let fiber := fun z => univ.filter fun l => f l = z
  have he (x : κ) : (fiber x).card = (fiber y).card := by
    obtain ⟨a,ha⟩ := hf (y-x)
    refine card_bij' (fun i _ => i+a) (fun j _ => j-a) ?_ ?_ ?_ ?_
    · intro i hi
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_add, (mem_filter.mp hi).2, ha]; abel⟩
    · intro j hj
      exact mem_filter.mpr ⟨mem_univ _,by rw [map_sub, (mem_filter.mp hj).2, ha]; abel⟩
    · intro i _; simp
    · intro j _; simp
  have hs : (Fintype.card κ:ℝ) * (fiber y).card = Fintype.card Λ := by
    have h := sum_fiberwise_of_maps_to (s := univ) (g := f)
      (fun i _ => mem_univ (f i)) (fun _ => (1:ℝ))
    simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at h
    calc
      _ = ∑ i : κ, ((fiber i).card : ℝ) := by simp [he]
      _ = _ := h
  have hκ : 0 < (Fintype.card κ:ℝ) := by positivity
  have hΛ : 0 < (Fintype.card Λ:ℝ) := by positivity
  rw [← Law.prob_avg]
  simp only [Law.prob,random,uniform,mem_univ,↓reduceIte,sum_const,nsmul_eq_mul,card_univ]
  rw [← div_eq_mul_inv, div_eq_div_iff hΛ.ne' hκ.ne',one_mul,mul_comm]
  exact hs

variable {ι : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]

def hash (l : ι → ZMod p) (v : ι → ℤ) : ZMod p := ∑ i, (v i : ZMod p) * l i

theorem hash_add (l : ι → ZMod p) (x y : ι → ℤ) :
    hash l (x+y) = hash l x + hash l y := by simp [hash, add_mul, sum_add_distrib]

theorem hash_sub (l : ι → ZMod p) (x y : ι → ℤ) :
    hash l (x-y) = hash l x - hash l y := by simp [hash, sub_mul, sum_sub_distrib]

variable [DecidableEq ι]

theorem hash_uniform (x : ι → ℤ) (hx : ∃ i, (x i : ZMod p) ≠ 0) (y : ZMod p) :
    (random (ι → ZMod p)).avg (fun l => if hash l x = y then 1 else 0) = 1/(p:ℝ) := by
  let f : (ι → ZMod p) →+ ZMod p := {
    toFun := fun l => hash l x
    map_zero' := by simp [hash]
    map_add' := fun u v => by simp [hash,mul_add,sum_add_distrib] }
  have hf : Function.Surjective f := by
    obtain ⟨i,hi⟩ := hx
    intro z
    refine ⟨fun j => if j = i then z / (x i:ZMod p) else 0, ?_⟩
    simp [f, hash, mul_ite, mul_div_cancel₀ _ hi]
  have h := uniform_image f hf y
  rw [ZMod.card] at h
  refine Eq.trans ?_ h
  apply Law.avg_congr
  intro l _
  by_cases he : hash l x = y
  · simp [f, he]; exact he
  · simp [f, he]; exact he

theorem hash_collision (x y : ι → ℤ) (hx : ∃ i, ((x i-y i : ℤ) : ZMod p) ≠ 0) :
    (random (ι → ZMod p)).avg (fun l => if hash l x = hash l y then 1 else 0) = 1/(p:ℝ) := by
  simpa [hash_sub,sub_eq_zero] using hash_uniform (p := p) (x-y) hx 0


theorem hash_separates (x y : ι → ℤ) (hne : x ≠ y)
    (hp : ∀ i, (x i - y i).natAbs < p) :
    (random (ι → ZMod p)).avg (fun l => if hash l x = hash l y then 1 else 0) = 1/(p:ℝ) := by
  apply hash_collision
  by_contra! h
  apply hne
  funext i
  have hd := (CharP.intCast_eq_zero_iff (ZMod p) p _).mp (h i)
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using hp i))

end C3c.Lower.Hash
