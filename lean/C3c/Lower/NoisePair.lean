module

public import C3c.Lower.Noise

@[expose] public section

/-! L-NoisePair-u. For each lower bound we reconstruct the three independent
inputs from the observation and one or two integer coordinates. For the
target we first disclose ξ₃ and then ξ₂. Each disclosure is charged using
its own linear predictor. This implements the needed instances of L-Unimod
without a general matrix or differential entropy theorem. -/

noncomputable section
namespace C3c.Lower.Noise
open Mixed

def m₁ (k : ℕ) : ℝ := l₁ k + (l₃ k : ℝ)
def m₂ (k : ℕ) : ℝ := (l₂ k : ℝ) - l₃ k

theorem first_upper {k : ℕ} (hk : 0 < k) :
    H (source k) Z₁ ≤ g k + log₂ (1+u)/2 + (1/3)/(1+u)/N k := by
  have h := gauss_form hk Z₁ (fun _ => ()) id (fun _ _ _ e => e)
    (fun _ => m₁ k) 1 0 1 (1+u) (by norm_num [u]) (by
      intro i
      simp [Z₁, m₁, form, centered]
      ring) (by unfold a b c; ring)
  simpa only [Function.comp_def, Law.H_const, zero_add] using h

theorem second_upper {k : ℕ} (hk : 0 < k) :
    H (source k) pair ≤ H (source k) Z₁ +
      (g k + log₂ (d/(1+u))/2) + (1/3)/(d/(1+u))/N k := by
  refine gauss_form hk pair Prod.fst Prod.snd (fun _ _ => Prod.ext)
    (fun z => m₂ k - x/(1+u)*((z : ℝ)-m₁ k))
    (x/(1+u)) 1 (x/(1+u)-1) _ (by norm_num [d,u,x]) ?_ ?_
  · intro i
    simp only [pair, Z₁, Z₂, m₁, m₂, form, centered]
    push_cast
    ring
  · norm_num [a,b,c,d,u,x]

theorem pair_upper {k : ℕ} (hk : 0 < k) :
    H (source k) pair ≤ 2*g k + log₂ d/2 + 1/N k := by
  have hσ : 0 < 1+u := by norm_num [u]
  have hlog := log_mul_bits (show 0 < d/(1+u) by norm_num [d,u,x]) hσ
  rw [div_mul_cancel₀ _ hσ.ne'] at hlog
  have he : (1/3)/(1+u) + (1/3)/(d/(1+u)) ≤ 1 := by norm_num [u,d,x]
  have h := div_le_div_of_nonneg_right he (N_pos hk).le
  rw [add_div] at h
  linarith [first_upper hk, second_upper hk]

theorem pair_disclosure {k : ℕ} (hk : 0 < k) :
    entropy (source k) ≤ H (source k) pair +
      (g k + log₂ (a*b*c/d)/2) + (1/3)/(a*b*c/d)/N k := by
  rw [← Law.H_id]
  refine gauss_form hk id pair (fun p => (p.2.2:ℤ)) ?_
    (fun z => (l₃ k : ℝ) + c*b/d*((z.1:ℝ)-m₁ k) - c*a/d*((z.2:ℝ)-m₂ k))
    (-(c*b/d)) (c*a/d) (1-c*b/d-c*a/d) _ (by norm_num [a,b,c,d,u,x]) ?_ ?_
  · rintro ⟨i,j,l⟩ ⟨i',j',l'⟩ h e
    simp only [pair, Z₁, Z₂, Prod.mk.injEq] at h ⊢
    dsimp at e
    omega
  · intro i
    simp only [id, pair, Z₁, Z₂, m₁, m₂, form, centered]
    push_cast
    ring
  · norm_num [a,b,c,d,u,x]

theorem pair_lower {k : ℕ} (hk : 0 < k) :
    2*g k + log₂ d/2 - 72/N k ≤ H (source k) pair := by
  have hd : 0 < d := by norm_num [d,u,x]
  have hlog := log_mul_bits (show 0 < a*b*c/d by norm_num [a,b,c,d,u,x]) hd
  rw [div_mul_cancel₀ _ hd.ne'] at hlog
  have he : (1/a+1/b+1/c) + (1/3)/(a*b*c/d) ≤ 72 := by norm_num [a,b,c,d,u,x]
  have h := div_le_div_of_nonneg_right he (N_pos hk).le
  rw [add_div] at h
  linarith [source_entropy hk, pair_disclosure hk]

def auxTarget (i : Ω) := (target i, (i.2.2 : ℤ))

theorem disclose_third {k : ℕ} (hk : 0 < k) :
    H (source k) auxTarget ≤ H (source k) target +
      (g k + log₂ (c*t/v)/2) + (1/3)/(c*t/v)/N k := by
  refine gauss_form hk auxTarget Prod.fst Prod.snd (fun _ _ => Prod.ext)
    (fun z => (l₃ k:ℝ) + 3*c/v*((z:ℝ) - (m₁ k - 2*m₂ k)))
    (-(3*c/v)) (6*c/v) (1-9*c/v) _ (by norm_num [a,b,c,t,v,u,x]) ?_ ?_
  · intro i
    simp only [auxTarget, target, Z₁, Z₂, m₁, m₂, form, centered]
    push_cast
    ring
  · norm_num [a,b,c,t,v,u,x]

theorem disclose_second {k : ℕ} (hk : 0 < k) :
    entropy (source k) ≤ H (source k) auxTarget +
      (g k + log₂ (a*b/t)/2) + (1/3)/(a*b/t)/N k := by
  rw [← Law.H_id]
  refine gauss_form hk id auxTarget (fun p => (p.2.1 : ℤ)) ?_
    (fun z => (l₂ k:ℝ) - 2*b/t*((z.1:ℝ) - 3*z.2 - ((l₁ k:ℝ) - 2*l₂ k)))
    (2*b/t) (1-4*b/t) 0 _ (by norm_num [a,b,t,u,x]) ?_ ?_
  · rintro ⟨i,j,l⟩ ⟨i',j',l'⟩ h e
    simp only [auxTarget, target, Z₁, Z₂, Prod.mk.injEq] at h ⊢
    dsimp at e
    omega
  · intro i
    simp only [id, auxTarget, target, Z₁, Z₂, form, centered]
    push_cast
    ring
  · norm_num [a,b,c,t,u,x]

theorem target_lower {k : ℕ} (hk : 0 < k) :
    g k + log₂ v/2 - 74/N k ≤ H (source k) target := by
  have hv : 0 < v := by norm_num [v,u,x]
  have ht : 0 < t := by norm_num [t,a,b,u,x]
  have h₁ : 0 < a*b/t := by norm_num [a,b,t,u,x]
  have h₂ : 0 < c*t/v := by norm_num [c,t,a,b,v,u,x]
  have hlog := log_mul_bits (mul_pos h₁ h₂) hv
  rw [show a*b/t*(c*t/v)*v = a*b*c by field_simp, log_mul_bits h₁ h₂] at hlog
  have he : (1/a+1/b+1/c) + (1/3)/(a*b/t) + (1/3)/(c*t/v) ≤ 74 := by
    norm_num [a,b,c,t,v,u,x]
  have h := div_le_div_of_nonneg_right he (N_pos hk).le
  rw [add_div, add_div (1/a+1/b+1/c)] at h
  linarith [source_entropy hk, disclose_third hk, disclose_second hk]

inductive Test
  | s | t | plus | minus

def Test.apply : Test → ℤ × ℤ → ℤ
  | .s => Prod.fst
  | .t => Prod.snd
  | .plus => fun z => z.1 + z.2
  | .minus => fun z => z.1 - z.2

def Test.σ : Test → ℝ
  | .s => 1+u
  | .t => 1-u
  | .plus => 2-2*x
  | .minus => 2+2*x

theorem Test.center (F : Test) (k : ℕ) :
    ∃ M r s w : ℝ, (∀ p, (F.apply (pair p) : ℝ) - M = form k r s w p) ∧
      r^2*a + s^2*b + w^2*c = F.σ := by
  cases F
  · refine ⟨m₁ k,1,0,1,?_,?_⟩
    · intro p; simp [Test.apply, pair, Z₁, m₁, form, centered]; ring
    · unfold Test.σ a b c; ring
  · refine ⟨m₂ k,0,1,-1,?_,?_⟩
    · intro p; simp [Test.apply, pair, Z₂, m₂, form, centered]; ring
    · unfold Test.σ a b c; ring
  · refine ⟨m₁ k+m₂ k,1,1,0,?_,?_⟩
    · intro p; simp [Test.apply, pair, Z₁, Z₂, m₁, m₂, form, centered]; ring
    · unfold Test.σ a b c; ring
  · refine ⟨m₁ k-m₂ k,1,-1,2,?_,?_⟩
    · intro p; simp [Test.apply, pair, Z₁, Z₂, m₁, m₂, form, centered]; ring
    · unfold Test.σ a b c; ring

theorem test_upper {k : ℕ} (hk : 0 < k) (F : Test) {α : Type*} (ν : Law α) (C : α → ℤ)
    (hC : (∀ i ∈ ν.support, C i = 0 ∨ C i = 1) ∨
          (∀ i ∈ ν.support, C i = -1 ∨ C i = 0)) :
    H ((source k).prod ν) (fun p => F.apply (pair p.1) + C p.2) ≤
      g k + log₂ F.σ/2 + 2/N k := by
  obtain ⟨M,r,s,w,hf,hv⟩ := F.center k
  obtain ⟨m,hm⟩ : ∃ m : ℝ, ∀ i ∈ ν.support, ((C i:ℝ)-m)^2 = 1/4 := by
    rcases hC with h|h
    · refine ⟨1/2,fun i hi => ?_⟩
      rcases h i hi with hi|hi <;> rw [hi] <;> norm_num
    · refine ⟨-1/2,fun i hi => ?_⟩
      rcases h i hi with hi|hi <;> rw [hi] <;> norm_num
  have hσ : 0 < F.σ := by cases F <;> norm_num [Test.σ,u,x]
  have h := gauss_step hk ((source k).prod ν) (fun p => F.apply (pair p.1) + C p.2)
    (fun _ => ()) id (fun _ _ _ e => e) (fun _ => M+m) hσ (by norm_num : (0:ℝ) ≤ 1) (by
      simp only [id, Int.cast_add, add_sub_add_comm, hf]
      rw [Law.avg_sq_add _ _ (form k r s w) (fun i => (C i:ℝ)-m) (form_mean _ _ _ _),
          form_var, hv, ν.avg_congr hm, Law.avg_const])
  have he : (1+1/3)/F.σ ≤ 2 := by cases F <;> norm_num [Test.σ,u,x]
  simp only [Function.comp_def, Law.H_const, zero_add] at h
  exact h.trans (add_le_add_right (div_le_div_of_nonneg_right he (N_pos hk).le) _)

/-- L-NoisePair-u with common constant 74. The individual estimates above
give the sharper costs 72, 1, 74 and 2 for the two joint bounds, target and
tests, respectively. The carry can be defined on any independent finite law. -/
theorem noisePair_u {k : ℕ} (hk : 0 < k) :
    |H (source k) pair - 2*g k - log₂ (1-u^2-x^2)/2| ≤ 74/N k ∧
    g k + log₂ (5-3*u+4*x)/2 - 74/N k ≤ H (source k) target ∧
    ∀ (F : Test) {α : Type*} (ν : Law α) (C : α → ℤ),
      ((∀ i ∈ ν.support, C i = 0 ∨ C i = 1) ∨
       (∀ i ∈ ν.support, C i = -1 ∨ C i = 0)) →
      H ((source k).prod ν) (fun p => F.apply (pair p.1) + C p.2) ≤
        g k + log₂ F.σ/2 + 74/N k := by
  refine ⟨?_, target_lower hk, ?_⟩
  · change |H (source k) pair - 2*g k - log₂ d/2| ≤ _
    rw [abs_le]
    constructor
    · linarith [pair_lower hk, div_le_div_of_nonneg_right
        (by norm_num : (72:ℝ) ≤ 74) (N_pos hk).le]
    · linarith [pair_upper hk, div_le_div_of_nonneg_right
        (by norm_num : (1:ℝ) ≤ 74) (N_pos hk).le]
  · intro F α ν C h
    exact (test_upper hk F ν C h).trans (add_le_add_right
      (div_le_div_of_nonneg_right (by norm_num) (N_pos hk).le) _)

end C3c.Lower.Noise
