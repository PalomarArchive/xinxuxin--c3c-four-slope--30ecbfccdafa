module

public import C3c.Cond292.Counts

@[expose] public section

/-! Averaged entropy after a random projection with deterministic side information.
A tangent bound on log of the collision mass avoids any decoding theorem. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Cond292.Law

variable {Ω H A B Y : Type} [Fintype Ω] [Fintype H] (μ : Law Ω) (ν : Law H)

lemma exchange (f : H → Ω → ℝ) :
    ν.E (fun h => μ.E (f h)) = μ.E (fun i => ν.E fun h => f h i) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  simp only [mul_left_comm]

lemma log_mean (f : H → ℝ) (hf : ∀ h, 0 < f h)
    {t : ℝ} (ht : 0 < t) (he : ν.E f ≤ t) :
    ν.E (fun h => log (f h)) ≤ log t := by
  have hp (h : H) : log (f h) ≤ t⁻¹*f h - 1 + log t := by
    have hi := log_le_sub_one_of_pos (div_pos (hf h) ht)
    rw [log_div (hf h).ne' ht.ne', div_eq_inv_mul] at hi
    linarith
  have hi := ν.E_mono hp
  rw [E_add, E_sub, E_mul, E_const, E_const] at hi
  have h := mul_le_mul_of_nonneg_left he (inv_pos.mpr ht).le
  rw [inv_mul_cancel₀ ht.ne'] at h
  linarith

def SeparatesWith (f : Ω → A) (g : Ω → B) (Z : H → Ω → Y) (q : ℝ) : Prop :=
  ∀ i j, f j ≠ f i →
    (ν.E fun h => if Z h j = Z h i then 1 else 0) ≤ if g j = g i then q else 0

lemma mean_mass (f : Ω → A) (g : Ω → B) (Z : H → Ω → Y) {q : ℝ}
    (hq : 0 ≤ q) (hz : ν.SeparatesWith f g Z q) (i : Ω) :
    (ν.E fun h => μ.mass (Z h) (Z h i)) ≤ μ.mass f (f i) + q * μ.mass g (g i) := by
  simp only [mass_E]
  rw [exchange μ ν (fun h j => if Z h j = Z h i then 1 else 0), ← E_mul, ← E_add]
  apply μ.E_mono
  intro j
  by_cases hf : f j = f i
  · have hp : (ν.E fun h => if Z h j = Z h i then 1 else 0) ≤ ν.E (fun _ => 1) :=
      ν.E_mono fun h => by split <;> norm_num
    rw [E_const] at hp
    simp only [hf, ite_true]
    exact hp.trans (le_add_of_nonneg_right (mul_nonneg hq (by split <;> norm_num)))
  · simpa [hf, mul_ite] using hz i j hf

lemma entropy_block (n : ℕ) (f : Ω → A) :
    (μ.iid n).H (fun x => f ∘ x) = n * μ.H f := by
  change (μ.iid n).E ((μ.iid n).info _) = _
  rw [funext (μ.iid_info n f), E_add, fluct_mean, E_const, zero_add]

lemma deviation (n : ℕ) (hn : 0 < (n:ℝ)) (f : Ω → ℝ) {δ : ℝ}
    (hd : 0 < δ) (hv : μ.variance f ≤ n * δ^2) :
    ((μ.iid n).E fun x => |μ.fluct f n x|) ≤ n * δ := by
  let t : ℝ := n * δ
  have ht : 0 < t := mul_pos hn hd
  have hi (x) : 2*t*|μ.fluct f n x| ≤ (μ.fluct f n x)^2 + t^2 := by
    nlinarith [sq_nonneg (|μ.fluct f n x|-t), sq_abs (μ.fluct f n x)]
  have he := (μ.iid n).E_mono hi
  rw [E_mul, E_add, fluct_square, E_const] at he
  apply le_of_mul_le_mul_left _ (show 0 < 2*t by positivity)
  unfold t at *
  nlinarith only [he, mul_le_mul_of_nonneg_left hv hn.le]

variable (f : Ω → A) (g : Ω → B) {n : ℕ} (Z : H → (Fin n → Ω) → Y)

lemma mean_info {q : ℝ} (hq : 0 < q)
    (hr : n*(μ.H f-μ.H g) ≤ -log q)
    (hz : ν.SeparatesWith (fun y => f ∘ y) (fun y => g ∘ y) Z q)
    (i : Fin n → Ω) :
    n*μ.H f - |μ.fluct (μ.info f) n i| - |μ.fluct (μ.info g) n i| - log 2 ≤
      ν.E (fun h => (μ.iid n).info (Z h) i) := by
  let t := -(n:ℝ)*μ.H f + |μ.fluct (μ.info f) n i| + |μ.fluct (μ.info g) n i|
  have ha := μ.iid_info n f i
  have hb := μ.iid_info n g i
  rw [info] at ha hb
  have h₁ : (μ.iid n).mass (fun y => f ∘ y) (f ∘ i) ≤ exp t := by
    apply (log_le_iff_le_exp ((μ.iid n).mass_pos (fun y => f ∘ y) i)).mp
    unfold t
    linarith only [ha, neg_le_abs (μ.fluct (μ.info f) n i), abs_nonneg (μ.fluct (μ.info g) n i)]
  have h₂ : q*(μ.iid n).mass (fun y => g ∘ y) (g ∘ i) ≤ exp t := by
    have hp := (μ.iid n).mass_pos (fun y => g ∘ y) i
    apply (log_le_iff_le_exp (mul_pos hq hp)).mp
    rw [log_mul hq.ne' hp.ne']
    unfold t
    linarith only [hr,hb,neg_le_abs (μ.fluct (μ.info g) n i),abs_nonneg (μ.fluct (μ.info f) n i)]
  have hm := (μ.iid n).mean_mass ν _ _ Z hq.le hz i
  have ht := ν.log_mean (fun h => (μ.iid n).mass (Z h) (Z h i))
    (fun h => (μ.iid n).mass_pos _ _) (show 0 < 2*exp t by positivity)
    (hm.trans (by rw [two_mul]; exact add_le_add h₁ h₂))
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at ht
  have hn (h) : (μ.iid n).info (Z h) i = (-1)*log ((μ.iid n).mass (Z h) (Z h i)) := by
    rw [info, neg_one_mul]
  rw [funext hn, E_mul]
  unfold t at ht
  linarith only [ht]

theorem compressed {q δ : ℝ} (hn : 0 < (n:ℝ)) (hδ : 0 < δ) (hq : 0 < q)
    (hr : n*(μ.H f-μ.H g) ≤ -log q)
    (hf : μ.variance (μ.info f) ≤ n*δ^2)
    (hg : μ.variance (μ.info g) ≤ n*δ^2)
    (hz : ν.SeparatesWith (fun y => f ∘ y) (fun y => g ∘ y) Z q) :
    n*μ.H f - n*δ - n*δ - log 2 ≤ ν.E (fun h => (μ.iid n).H (Z h)) := by
  have hi := (μ.iid n).E_mono (μ.mean_info ν f g Z hq hr hz)
  rw [E_sub, E_sub, E_sub, E_const, E_const, ← exchange (μ.iid n) ν (fun h => (μ.iid n).info (Z h))] at hi
  refine le_trans ?_ hi
  linarith only [μ.deviation n hn (μ.info f) hδ hf, μ.deviation n hn (μ.info g) hδ hg]

end Cond292.Law
