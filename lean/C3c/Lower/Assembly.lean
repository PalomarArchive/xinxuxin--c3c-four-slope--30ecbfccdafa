module

public import C3c.Lower.Margin
public import C3c.Lower.Corollary

@[expose] public section
/-! The mixed-modulus construction followed by amplification. -/
noncomputable section
namespace C3c.Lower
namespace Mixed
open Proj Noise Amp

variable {d m l r : ℕ}

abbrev law (d m l r : ℕ) := Lift.joint (ι := Idx d m l r) (words (d+m)) k₀
def S (r : ℕ) (M : Mat d m l) := Lift.line modulus (first r M) Z₁
def T (r : ℕ) (M : Mat d m l) := Lift.line modulus (second r M) Z₂

theorem test_line (r : ℕ) (M : Mat d m l) (F : Test) :
    (fun p => testVec F (S r M p) (T r M p)) =
      Lift.line modulus (Lift.row (first r M) (second r M) F) (F.apply ∘ pair) := by
  funext p i
  cases F <;> simp only [testVec,S,T,Lift.line,Lift.row,Test.apply,Function.comp_apply,pair] <;> ring

theorem target_line (r : ℕ) (M : Mat d m l) :
    (fun p => S r M p - 2 • T r M p) =
      Lift.line modulus (fun q i => first r M q i - 2*second r M q i) target := by
  funext p i
  simp only [S,T,Lift.line,Pi.sub_apply,Pi.add_apply,two_smul,target]
  ring

variable {M : Mat d m l}

theorem test_bound (h : Good r M) (F : Test) :
    H (law d m l r) (fun p => testVec F (S r M p) (T r M p)) ≤
      ↑(d+m)*(mixed.M+slack) + Fintype.card (Idx d m l r)*g k₀ := by
  rw [test_line]
  have h₁ := Lift.line_upper modulus (words (d+m)) k₀
    (canonical (r := r) _ M (read da)) (canonical (r := r) _ M (read db)) (by decide) F
  have h₂ := test_residue (r := r) M F (by norm_num [δ] : 0 ≤ δ) h.cost
  have h₃ := upper_budget h.large h.length (test_log F) (base F) (g k₀)
  refine h₁.trans ((add_le_add h₂ (mul_le_mul_of_nonneg_left ?_ (by positivity))).trans
    (h₃.trans (add_le_add_left (mul_le_mul_of_nonneg_left
      (add_le_add_left (base_bound F) _) (by positivity)) _)))
  exact add_le_add_right (div_le_div_of_nonneg_right (by norm_num) (by unfold N; positivity)) _

theorem target_bound (h : Good r M) :
    ↑(d+m)*(mixed.D-slack) + Fintype.card (Idx d m l r)*g k₀ ≤
      H (law d m l r) (fun p => S r M p - 2 • T r M p) := by
  rw [target_line]
  have h₁ := Lift.line_lower modulus (words (d+m)) k₀ mod_pos
    (fun q i => first r M q i - 2*second r M q i) target
  simp_rw [output_proj] at h₁
  have h₂ := lower_budget h.large h.length target_log (1+e₀) (g k₀)
  rw [show mixed.D = 1+e₀+γ*(log₂ v/2) by simp only [mixed,v]; ring]
  exact h₂.trans ((add_le_add h.target (mul_le_mul_of_nonneg_left
    (target_lower (k := k₀) (by decide)) (by positivity))).trans h₁)

theorem joint_bound (h : Good r M) :
    ↑(d+m)*(mixed.J-slack) + Fintype.card (Idx d m l r)*(2*g k₀) ≤
      H (law d m l r) (fun p => (S r M p,T r M p)) := by
  have h₁ := Lift.lifted_joint modulus (words (d+m)) k₀ mod_pos
    (canonical (r := r) _ M (read da)) (canonical (r := r) _ M (read db))
  have h₂ := lower_budget h.large h.length joint_log (1+U₀) (2*g k₀)
  rw [show mixed.J = 1+U₀+γ*(log₂ Noise.d/2) by simp only [mixed,Noise.d]; ring]
  refine h₂.trans ((add_le_add h.joint (mul_le_mul_of_nonneg_left ?_ (by positivity))).trans h₁.ge)
  exact le_trans (sub_le_sub_left (div_le_div_of_nonneg_right (by norm_num)
    (by unfold N; positivity)) _) (pair_lower (k := k₀) (by decide))

theorem stronger_sets : SetBound rate := by
  obtain ⟨d,m,l,r,M,h⟩ := good_matrices
  obtain ⟨_,hc,hc'⟩ := rate_bounds
  apply amplify_vectors (law d m l r) (S r M) (T r M) hc hc'
  intro F
  have hn : (0:ℝ) < ↑(d+m) := by linarith [h.large]
  have hm := mul_lt_mul_of_pos_left rate_margin hn
  have ht := mul_le_mul_of_nonneg_left (test_bound h F) (by linarith : 0 ≤ rate)
  have hy := mul_le_mul_of_nonneg_left (target_bound h) (by linarith : 0 ≤ 2-rate)
  have hj := mul_le_mul_of_nonneg_left (joint_bound h) (by linarith : 0 ≤ rate-1)
  linarith only [ht,hy,hj,hm]

end Mixed

end C3c.Lower
