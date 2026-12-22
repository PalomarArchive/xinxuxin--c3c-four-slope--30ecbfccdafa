module

public import C3c.Cond292.Entropy

@[expose] public section

/-! Entropy estimates on a uniform finite set. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Cond292.Law

variable {Ω A : Type} [Fintype Ω] (μ : Law Ω)

lemma H_card (f : Ω → A) :
    μ.H f ≤ log (univ.image f).card := by
  let s := univ.image f
  have hs : s.Nonempty := by
    by_contra! h
    have hh : (univ : Finset Ω) = ∅ := by simpa [s] using h
    have ht := μ.total
    rw [hh, sum_empty] at ht
    exact zero_ne_one ht
  have hp : (0:ℝ) < s.card := by exact_mod_cast card_pos.mpr hs
  have he : μ.cond f (fun _ => ()) ≤ μ.E (fun _ => log s.card) := by
    apply μ.code_bound _ _ _ (fun _ _ => (s.card:ℝ)⁻¹)
    · intro i j _
      rw [exp_neg, exp_log hp]
    · intro j
      rw [sum_const, nsmul_eq_mul]
      refine le_trans ?_ (mul_inv_cancel₀ hp.ne').le
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Nat.cast_le.mpr
      exact card_le_card (image_mono f (subset_univ _))
  have hz : μ.H (fun _ => ()) = 0 := by simp [H, mass, μ.total, E]
  have hf : μ.H (fun i => (f i, ())) = μ.H f := μ.H_eq fun i j => by simp
  rwa [cond, hf, hz, sub_zero, E_const] at he

def uniform (s : Finset A) (hn : 0 < s.card) : Law s where
  w _ := (s.card:ℝ)⁻¹
  pos _ := inv_pos.mpr (by exact_mod_cast hn)
  total := by
    simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast hn.ne')

variable {I G : Type} (s : Finset I) (hn : 0 < s.card)

lemma uniform_H_upper (f : I → G) :
    (uniform s hn).H (fun i => f i.val) ≤ log (s.image f).card := by
  apply le_trans ((uniform s hn).H_card _)
  have h : univ.image (fun i : s => f i.val) = s.image f := by
    ext x
    simp
  rw [h]

lemma uniform_H_inj (f : I → G) (hi : Set.InjOn f s) :
    (uniform s hn).H (fun i => f i.val) = log s.card := by
  have he (i : s) : (uniform s hn).mass (fun j => f j.val) (f i.val) = (s.card:ℝ)⁻¹ := by
    have hh : univ.filter (fun j : s => f j.val = f i.val) = {i} := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => Subtype.ext (hi j.property i.property h), fun h => by rw [h]⟩
    unfold mass
    rw [hh, sum_singleton]
    rfl
  rw [H]
  simp only [he, log_inv, neg_neg, E_const]

lemma uniform_H_lower (f : I → G) (K : ℝ) (hk : 0 < K)
    (hf : ∀ i ∈ s, ((s.filter fun j => f j = f i).card : ℝ) ≤ K) :
    log s.card - log K ≤ (uniform s hn).H (fun i => f i.val) := by
  rw [← (uniform s hn).E_const (log s.card - log K)]
  apply E_mono
  intro i
  have he : (uniform s hn).mass (fun j => f j.val) (f i.val) ≤ K / s.card := by
    have hc : (univ.filter (fun j : s => f j.val = f i.val)).card ≤
        (s.filter fun j => f j = f i.val).card :=
      card_le_card_of_injOn Subtype.val
        (fun j hj => mem_filter.mpr ⟨j.property, (mem_filter.mp hj).2⟩)
        (fun _ _ _ _ => Subtype.ext)
    simp only [mass, uniform, sum_const, nsmul_eq_mul, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans (hf _ i.property)) (by positivity)
  have hb := log_le_log ((uniform s hn).mass_pos (fun j => f j.val) i) he
  rw [log_div hk.ne' (by exact_mod_cast hn.ne')] at hb
  linarith

end Cond292.Law
