module

public import C3c.Lower.Bounds
public import C3c.Lower.Subadditivity

@[expose] public section

/-! The last implications of Theorem 1.1. A uniform distribution on a
difference-injective graph transfers its lower bound to entropy. We only
use integer laws and do not appeal to equality of the two exponents. -/

noncomputable section
namespace C3c.Lower
open Finset

theorem valid_two_ent : ValidExp_ent 2 := by
  intro μ
  have h : H μ diff ≤ H μ (fun p => (p.1,p.2)) :=
    μ.H_mono (fun i _ j _ e => congrArg diff (show i = j from e))
  have hx : H μ Prod.fst ≤ testMax μ := le_max_of_le_left (le_max_left _ _)
  have hy : H μ Prod.snd ≤ testMax μ := le_max_of_le_left (le_max_right _ _)
  exact h.trans ((μ.H_pair_le Prod.fst Prod.snd).trans (by linarith))

theorem valid_two_set : ValidExp_set 2 := by
  intro A B G hs _
  have h₁ : A.card ≤ size A B G := le_max_of_le_left (le_max_left _ _)
  have h₂ : B.card ≤ size A B G := le_max_of_le_left (le_max_right _ _)
  have h := (card_image_le (s := G) (f := diff)).trans (card_le_card hs)
  rw [card_product] at h
  rw [Real.rpow_two, sq]
  exact_mod_cast h.trans (Nat.mul_le_mul h₁ h₂)

theorem set_exponent {c : ℝ} (h : SetBound c) {C : ℝ} (hc : ValidExp_set C) : c ≤ C := by
  obtain ⟨A,B,G,hs,hn,_,hd⟩ := h 2
  have hN : 1 < (size A B G : ℝ) := by exact_mod_cast (show 1 < size A B G from hn)
  have hg : G.Nonempty := by
    by_contra! he
    have hp := Real.rpow_pos_of_pos (by linarith : 0 < (size A B G : ℝ)) c
    rw [he, image_empty, card_empty, Nat.cast_zero] at hd
    rw [he] at hp
    linarith
  by_contra! hlt
  exact (Real.rpow_lt_rpow_of_exponent_lt hN hlt).not_ge (hd.trans (hc A B G hs hg))

theorem entropy_exponent {c : ℝ} (hp : 0 < c) (h : EntropyBound c)
    {C : ℝ} (hc : ValidExp_ent C) : c ≤ C := by
  obtain ⟨μ,hμ,hm⟩ := h
  exact le_of_mul_le_mul_right (hμ.trans (hc μ)) (pos_of_mul_pos_right hm hp.le)

def uniform {α : Type*} (s : Finset α) (h : s.Nonempty) : Law α where
  support := s
  mass i := by classical exact if i ∈ s then (s.card : ℝ)⁻¹ else 0
  positive i hi := by
    classical
    simp only [ite_eq_left hi]
    have := card_pos.mpr h
    positivity
  outside i hi := by classical simp [hi]
  total := by
    classical
    rw [sum_congr rfl (g := fun _ => (s.card:ℝ)⁻¹) (fun i hi => ite_eq_left hi),
      sum_const, nsmul_eq_mul, mul_inv_cancel₀]
    exact_mod_cast (card_pos.mpr h).ne'

theorem uniform_testMax {A B : Finset ℤ} {G : Finset (ℤ × ℤ)}
    (hs : G ⊆ A ×ˢ B) (hg : G.Nonempty) :
    testMax (uniform G hg) ≤ log₂ (size A B G) := by
  simp only [testMax, max_le_iff]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · exact Law.H_le_log _ (s := A) (fun _ hi => (mem_product.mp (hs hi)).1)
      (le_max_of_le_left (le_max_left _ _))
  · exact Law.H_le_log _ (s := B) (fun _ hi => (mem_product.mp (hs hi)).2)
      (le_max_of_le_left (le_max_right _ _))
  · apply Law.H_le_log _ (s := restrictedSum G 1) _ (le_max_of_le_right (le_max_left _ _))
    intro i hi
    exact mem_image.mpr ⟨i,hi,by simp⟩
  · apply Law.H_le_log _ (s := restrictedSum G 2) _ (le_max_of_le_right (le_max_right _ _))
    exact fun _ hi => mem_image_of_mem _ hi

theorem entropy_of_sets {c : ℝ} (hp : 0 < c) (h : SetBound c) : EntropyBound c := by
  obtain ⟨A,B,G,hs,hn,hi,hd⟩ := h 2
  have hN : 1 < (size A B G : ℝ) := by exact_mod_cast (show 1 < size A B G from hn)
  have hpN : 0 < (size A B G : ℝ) := by linarith
  rw [card_image_of_injOn hi] at hd
  have hg : G.Nonempty := card_pos.mp (by
    exact_mod_cast (Real.rpow_pos_of_pos hpN c).trans_le hd)
  let μ := uniform G hg
  have he : H μ diff = log₂ G.card := μ.H_card_eq hi (by
    intro i h
    change i ∈ G at h
    simp [μ, uniform, h])
  have hr : c * log₂ (size A B G) ≤ H μ diff := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos hpN c) hd
    rw [Real.log_rpow hpN] at hh
    rw [he, log₂, log₂, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hh (Real.log_pos (by norm_num : (1:ℝ) < 2)).le
  refine ⟨μ, (mul_le_mul_of_nonneg_left (uniform_testMax hs hg) hp.le).trans hr, ?_⟩
  have hx : 0 < log₂ (size A B G) :=
    div_pos (Real.log_pos hN) (Real.log_pos (by norm_num : (1:ℝ) < 2))
  have hu := valid_two_ent μ
  exact mul_pos hp (by linarith [mul_pos hp hx])

theorem conclusion_of_sets {c : ℝ} (hc : c₁ < c) (h : SetBound c) : Conclusion := by
  have hp : 0 < c₁ := by norm_num [c₁]
  have he := entropy_of_sets (hp.trans hc) h
  have he' : EntropyBound c₁ := by
    obtain ⟨μ,hm,hpos⟩ := he
    have ht := pos_of_mul_pos_right hpos (hp.trans hc).le
    exact ⟨μ,(mul_le_mul_of_nonneg_right hc.le ht.le).trans hm,mul_pos hp ht⟩
  have hs : SetBound c₁ := by
    intro n
    obtain ⟨A,B,G,hg,hn,hi,hd⟩ := h (max n 1)
    have hN : 1 ≤ (size A B G : ℝ) := by
      exact_mod_cast (le_max_right n 1).trans hn
    exact ⟨A,B,G,hg,(le_max_left _ _).trans hn,hi,
      (Real.rpow_le_rpow_of_exponent_le hN hc.le).trans hd⟩
  have hent : c ≤ C3c_ent := le_csInf ⟨2,valid_two_ent⟩ fun _ => entropy_exponent (hp.trans hc) he
  have hset : c ≤ C3c_set := le_csInf ⟨2,valid_two_set⟩ fun _ => set_exponent h
  exact ⟨he',hs,fun _ => entropy_exponent hp he',hc.le.trans hent,
    hc.le.trans hset,hc.trans_le hent⟩

end C3c.Lower
