module

public import C3c.Lower.Gaussian
public import C3c.Lower.Product
public import C3c.Lower.Digits

@[expose] public section

/-! The asymmetric noise pair. The parameter k is the number of blocks
of 2·10¹⁸ trials. We condition one scalar at a time, so the only analytic
input to the upper bounds is the one-dimensional Gaussian integral. -/

noncomputable section
namespace C3c.Lower.Noise
open Real Mixed

def a : ℝ := 1+u-x
def b : ℝ := 1-u-x
def c : ℝ := x
def d : ℝ := 1-u^2-x^2
def t : ℝ := a+4*b
def v : ℝ := 5-3*u+4*x

def N (k : ℕ) : ℝ := 2*10^18*k
def l₁ (k : ℕ) : ℕ := 980639550200179077*k
def l₂ (k : ℕ) : ℕ := 980666268533472091*k
def l₃ (k : ℕ) : ℕ := 19347090633174416*k

theorem trials (k : ℕ) :
    2*(l₁ k : ℝ) = a*N k ∧ 2*(l₂ k : ℝ) = b*N k ∧ 2*(l₃ k : ℝ) = c*N k := by
  norm_num [l₁, l₂, l₃, N, a, b, c, u, x]
  constructor <;> first | ring1 | (constructor <;> ring)

abbrev Ω := ℕ × ℕ × ℕ

def source (k : ℕ) := (binom (2*l₁ k)).prod
  ((binom (2*l₂ k)).prod (binom (2*l₃ k)))

def Z₁ (p : Ω) := (p.1 : ℤ) + p.2.2
def Z₂ (p : Ω) := (p.2.1 : ℤ) - p.2.2
def pair (p : Ω) := (Z₁ p, Z₂ p)
def target (p : Ω) := Z₁ p - 2*Z₂ p

def centered (l : ℕ) (r : ℝ) (i : ℕ) : ℝ := r * ((i:ℝ) - l)

def form (k : ℕ) (r s w : ℝ) (p : Ω) :=
  centered (l₁ k) r p.1 + (centered (l₂ k) s p.2.1 + centered (l₃ k) w p.2.2)

theorem centered_mean (l : ℕ) (r : ℝ) : (binom (2*l)).avg (centered l r) = 0 := by
  have h := binom_mean (2*l)
  push_cast at h
  rw [mul_div_cancel_left₀ (l:ℝ) (by norm_num : (2:ℝ) ≠ 0)] at h
  unfold centered
  rw [Law.avg_mul, h, mul_zero]

theorem centered_var (l : ℕ) (r : ℝ) :
    (binom (2*l)).avg (fun i => centered l r i ^ 2) = r^2 * (l/2) := by
  have h := binom_var (2*l)
  push_cast at h
  rw [mul_div_cancel_left₀ (l:ℝ) (by norm_num : (2:ℝ) ≠ 0)] at h
  simp only [centered, mul_pow]
  rw [Law.avg_mul, h]
  ring

theorem form_mean (k : ℕ) (r s w : ℝ) :
    (source k).avg (form k r s w) = 0 := by
  unfold source form
  simp only [Law.avg_prod, Law.avg_add, Law.avg_const, centered_mean, add_zero]

theorem form_var (k : ℕ) (r s w : ℝ) :
    (source k).avg (fun p => form k r s w p ^ 2) =
      N k/4 * (r^2*a + s^2*b + w^2*c) := by
  unfold source form
  rw [Law.avg_sq_add _ _ _ (fun p : ℕ × ℕ =>
        centered (l₂ k) s p.1 + centered (l₃ k) w p.2) (centered_mean _ _),
      Law.avg_sq_add _ _ _ _ (centered_mean _ _)]
  simp only [centered_var]
  obtain ⟨h₁,h₂,h₃⟩ := trials k
  linarith [congrArg (fun z => r^2*z) h₁, congrArg (fun z => s^2*z) h₂,
    congrArg (fun z => w^2*z) h₃]

def g (k : ℕ) := log₂ (2*π*exp 1*N k/4)/2

theorem N_pos {k : ℕ} (hk : 0 < k) : 0 < N k := by unfold N; positivity

theorem log_mul_bits {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    log₂ (s*t) = log₂ s + log₂ t := by
  unfold log₂
  rw [Real.log_mul hs.ne' ht.ne', add_div]

theorem gauss_step {α β δ : Type*} {k : ℕ} (hk : 0 < k)
    (μ : Law α) (f : α → β) (side : β → δ) (z : β → ℤ)
    (hi : ∀ i j, side i = side j → z i = z j → i = j)
    (m : δ → ℝ) {σ r : ℝ} (hσ : 0 < σ) (hr : 0 ≤ r)
    (h : μ.avg (fun i => ((z (f i) : ℝ) - m (side (f i)))^2) ≤ N k/4*σ + r/4) :
    H μ f ≤ H μ (side ∘ f) + (g k + log₂ σ/2) + (r+1/3)/σ/N k := by
  have hn := N_pos hk
  have h₂ : 1/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hp : 0 < 2/(N k*σ) := by positivity
  have hc := gauss_code μ f side z hi m hp
  have hid : log (π/(2/(N k*σ))) = log (2*π*exp 1*N k/4) + log σ - 1 := by
    rw [← Real.log_mul (by positivity) hσ.ne',
      show 2*π*exp 1*N k/4*σ = π/(2/(N k*σ))*exp 1 by field_simp; norm_num,
      Real.log_mul (by positivity) (by positivity), Real.log_exp]
    ring
  rw [hid] at hc
  have hh : 2/(N k*σ) * (N k/4*σ + r/4 + 1/12) =
      1/2 + (r+1/3)/σ/N k * (1/2) := by field_simp; ring
  have ht := mul_le_mul_of_nonneg_left (add_le_add_left h (1/12)) hp.le
  rw [hh] at ht
  have he := mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ (r+1/3)/σ/N k)
  have h₂' : 0 < log 2 := by linarith
  apply le_of_mul_le_mul_right _ h₂'
  have aux (y : ℝ) : log₂ y/2 * log 2 = log y/2 := by
    unfold log₂
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ h₂'.ne']
  unfold g
  rw [add_mul, add_mul, add_mul, aux, aux]
  linarith

theorem gauss_form {β δ : Type*} {k : ℕ} (hk : 0 < k)
    (f : Ω → β) (side : β → δ) (z : β → ℤ)
    (hi : ∀ i j, side i = side j → z i = z j → i = j)
    (m : δ → ℝ) (r s w σ : ℝ) (hσ : 0 < σ)
    (he : ∀ i, (z (f i) : ℝ) - m (side (f i)) = form k r s w i)
    (hv : r^2*a + s^2*b + w^2*c = σ) :
    H (source k) f ≤ H (source k) (side ∘ f) + (g k + log₂ σ/2) + (1/3)/σ/N k := by
  have h := gauss_step hk (source k) f side z hi m hσ (le_refl (0:ℝ)) (by
    simp_rw [he]
    rw [form_var, hv, zero_div, add_zero])
  simpa only [zero_add] using h

private theorem one_binom {k l : ℕ} {σ : ℝ} (hk : 0 < k) (hl : 0 < l) (hs : 0 < σ)
    (he : 2*(l:ℝ) = σ*N k) :
    g k + log₂ σ/2 - (1/σ)/N k ≤ entropy (binom (2*l)) := by
  have hn := N_pos hk
  have hi : π*exp 1*l = 2*π*exp 1*N k/4*σ := by
    linarith [congrArg (fun y => π*exp 1*y) he]
  have h := binom_entropy l hl
  rw [hi, log_mul_bits (by positivity) hs, he, ← div_div] at h
  unfold g
  linarith

theorem source_entropy {k : ℕ} (hk : 0 < k) :
    3*g k + log₂ (a*b*c)/2 - (1/a+1/b+1/c)/N k ≤ entropy (source k) := by
  obtain ⟨h₁,h₂,h₃⟩ := trials k
  have ha : 0 < a := by norm_num [a,u,x]
  have hb : 0 < b := by norm_num [b,u,x]
  have hc : 0 < c := by norm_num [c,x]
  rw [source, Law.entropy_prod, Law.entropy_prod, log_mul_bits (mul_pos ha hb) hc,
    log_mul_bits ha hb, add_div (1/a+1/b), add_div (1/a)]
  linarith [one_binom hk (by unfold l₁; positivity) ha h₁,
    one_binom hk (by unfold l₂; positivity) hb h₂,
    one_binom hk (by unfold l₃; positivity) hc h₃]

end C3c.Lower.Noise
