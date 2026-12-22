module

public import C3c.Cond292.Entropy

@[expose] public section

/-! Finite first-moment estimates for choosing a common hash and its labels. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Cond292
namespace Law
variable {Ω I : Type} [Fintype Ω] (μ : Law Ω)

lemma E_sum (s : Finset I) (f : I → Ω → ℝ) :
    μ.E (fun h => ∑ i ∈ s, f i h) = ∑ i ∈ s, μ.E (f i) := by
  simp only [E, mul_sum]
  rw [sum_comm]

lemma E_some (f : Ω → ℝ) (t : ℝ) (hf : μ.E f ≤ t) : ∃ h, f h ≤ t := by
  have hn : (univ : Finset Ω).Nonempty := by
    by_contra! he
    have h := μ.total
    rw [he, sum_empty] at h
    exact zero_ne_one h
  have h := hf.trans (μ.E_const t).symm.le
  unfold E at h
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le hn h
  exact ⟨i, le_of_mul_le_mul_left hi (μ.pos i)⟩

end Law

namespace Hash
variable {Ω I A B : Type} [Fintype Ω] (μ : Law Ω)

def others (s : Finset I) (f : I → A) (i : I) :=
  s.filter fun j => j ≠ i ∧ f j = f i

def sparse (f : Ω → I → A) (s : Finset I) (p : ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, j ≠ i → (μ.E fun h => if f h j = f h i then 1 else 0) ≤ p

lemma others_bound (f : Ω → I → A) (s : Finset I) (p : ℝ) (hp : 0 ≤ p)
    (hf : sparse μ f s p) (i : I) (hi : i ∈ s) :
    (μ.E fun h => ((others s (f h) i).card : ℝ)) ≤ s.card * p := by
  let g (j : I) (h : Ω) := if j ≠ i ∧ f h j = f h i then (1:ℝ) else 0
  have hg (j) (hj : j ∈ s) : μ.E (g j) ≤ p := by
    by_cases he : j = i
    · simpa only [g, he, ne_eq, not_true_eq_false, false_and, ite_false, μ.E_const] using hp
    · simpa [g, he] using hf i hi j hj he
  have eq (h : Ω) : ((others s (f h) i).card : ℝ) = ∑ j ∈ s, g j h := by
    simp only [others, g, sum_boole]
  simp only [eq, Law.E_sum]
  simpa using (sum_le_sum hg : ∑ j ∈ s, μ.E (g j) ≤ ∑ _ ∈ s, p)

lemma small_bucket (s : Finset I) (f : I → A) (i : I) (k : ℝ)
    (h : ((others s f i).card:ℝ) < k) :
    ((s.filter fun j => f j = f i).card : ℝ) ≤ k + 1 := by
  have hsub : (s.filter fun j => f j = f i) ⊆ insert i (others s f i) := by
    intro j hj
    by_cases he : j = i
    · simp [he]
    · simp only [mem_filter] at hj
      exact mem_insert_of_mem (mem_filter.mpr ⟨hj.1, he, hj.2⟩)
  have hle := (card_le_card hsub).trans (card_insert_le ..)
  exact (Nat.cast_le.mpr hle : ((_ : ℕ):ℝ) ≤ _).trans (by push_cast; linarith)

/-- Choose a hash and a label cell containing many edges of score below one. -/
lemma choose_slice [Fintype I] [Fintype B] [Nonempty B] (tag : Ω → I → B) (score : I → Ω → ℝ)
    (hpos : ∀ i h, 0 ≤ score i h) (he : ∀ i, μ.E (score i) ≤ 1/2)
    (n : ℕ) (hn : 2 * n * Fintype.card B ≤ Fintype.card I) :
    ∃ (h : Ω) (b : B) (s : Finset I), s.card = n ∧
      ∀ i ∈ s, tag h i = b ∧ score i h < 1 := by
  have he' : (μ.E fun h => ∑ i, score i h) ≤ Fintype.card I * (1/2:ℝ) := by
    rw [μ.E_sum]
    simpa using (sum_le_sum (s := univ) fun i _ => he i)
  obtain ⟨h, hh⟩ := μ.E_some _ _ he'
  let g := univ.filter fun i => score i h < 1
  have hg : (Fintype.card I:ℝ) ≤ (g.card:ℝ) + ∑ i, score i h := by
    have h₁ (i : I) : (1:ℝ) ≤ (if score i h < 1 then 1 else 0) + score i h := by
      split <;> linarith [hpos i h]
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_one, sum_add_distrib,
      sum_boole, g] using sum_le_sum (s := univ) (fun i _ => h₁ i)
  have hs : (∑ _ : B, (n:ℝ)) ≤ ∑ b : B, ∑ _ ∈ g.filter (fun i => tag h i = b), (1:ℝ) := by
    rw [sum_fiberwise g (tag h)]
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]
    have hn' : 2*(n:ℝ)*Fintype.card B ≤ Fintype.card I := by exact_mod_cast hn
    linarith
  obtain ⟨b, _, hb⟩ := exists_le_of_sum_le univ_nonempty hs
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.cast_le] at hb
  obtain ⟨s, hsub, hn⟩ := exists_subset_card_eq hb
  exact ⟨h,b,s,hn,fun i hi =>
    ⟨(mem_filter.mp (hsub hi)).2, (mem_filter.mp (mem_filter.mp (hsub hi)).1).2⟩⟩

end Hash
end Cond292
