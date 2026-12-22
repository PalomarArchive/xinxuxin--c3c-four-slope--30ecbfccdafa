module

public import C3c.Cond292.Compression

@[expose] public section

/-! Two collision rates according to whether the finer side information agrees. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Cond292.Law

variable {Ω H A B C Y : Type} [Fintype Ω] [Fintype H] (μ : Law Ω) (ν : Law H)

def TwoRates (f : Ω → A) (g : Ω → B) (s : Ω → C) (Z : H → Ω → Y) (q r : ℝ) : Prop :=
  ∀ i j, f j ≠ f i →
    (ν.E fun h => if Z h j = Z h i then 1 else 0) ≤
      if g j = g i then (if s j = s i then r else q) else 0

lemma side_mass (f : Ω → A) (g : Ω → B) (s : Ω → C) (Z : H → Ω → Y) {q r : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hz : ν.TwoRates f g s Z q r) (i : Ω) :
    (ν.E fun h => μ.mass (Z h) (Z h i)) ≤
      μ.mass f (f i) + q * μ.mass g (g i) + r * μ.mass s (s i) := by
  simp only [mass_E]
  rw [exchange μ ν (fun h j => if Z h j = Z h i then 1 else 0), ← E_mul, ← E_mul, ← E_add, ← E_add]
  apply μ.E_mono
  intro j
  by_cases hf : f j = f i
  · have hp : (ν.E fun h => if Z h j = Z h i then 1 else 0) ≤ ν.E (fun _ => 1) :=
      ν.E_mono fun h => by split <;> norm_num
    rw [E_const] at hp
    simp only [hf, ite_true]
    apply hp.trans
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (mul_nonneg hq (by split <;> norm_num)))
      (mul_nonneg hr (by split <;> norm_num))
  · apply (hz i j hf).trans
    by_cases hg : g j = g i <;> by_cases hs : s j = s i <;> simp [hf,hg,hs,hq,hr]

variable (f : Ω → A) (g : Ω → B) (s : Ω → C) {n : ℕ} (Z : H → (Fin n → Ω) → Y)

lemma side_info {q r : ℝ} (hq : 0 < q) (hr₀ : 0 < r)
    (hs : n*(μ.H f-μ.H s) ≤ -log r)
    (hr : n*(μ.H f-μ.H g) ≤ -log q)
    (hz : ν.TwoRates (fun y => f ∘ y) (fun y => g ∘ y) (fun y => s ∘ y) Z q r)
    (i : Fin n → Ω) :
    n*μ.H f - |μ.fluct (μ.info f) n i| - |μ.fluct (μ.info g) n i| - |μ.fluct (μ.info s) n i| - log 3 ≤
      ν.E (fun h => (μ.iid n).info (Z h) i) := by
  let t := -(n:ℝ)*μ.H f + |μ.fluct (μ.info f) n i| + |μ.fluct (μ.info g) n i|
    + |μ.fluct (μ.info s) n i|
  have ha := μ.iid_info n f i
  have hb := μ.iid_info n g i
  have hc := μ.iid_info n s i
  rw [info] at ha hb hc
  have h₁ : (μ.iid n).mass (fun y => f ∘ y) (f ∘ i) ≤ exp t := by
    apply (log_le_iff_le_exp ((μ.iid n).mass_pos (fun y => f ∘ y) i)).mp
    unfold t
    linarith only [ha, neg_le_abs (μ.fluct (μ.info f) n i), abs_nonneg (μ.fluct (μ.info g) n i),
      abs_nonneg (μ.fluct (μ.info s) n i)]
  have h₂ : q*(μ.iid n).mass (fun y => g ∘ y) (g ∘ i) ≤ exp t := by
    have hp := (μ.iid n).mass_pos (fun y => g ∘ y) i
    apply (log_le_iff_le_exp (mul_pos hq hp)).mp
    rw [log_mul hq.ne' hp.ne']
    unfold t
    linarith only [hr,hb,neg_le_abs (μ.fluct (μ.info g) n i),abs_nonneg (μ.fluct (μ.info f) n i),
      abs_nonneg (μ.fluct (μ.info s) n i)]
  have h₃ : r*(μ.iid n).mass (fun y => s ∘ y) (s ∘ i) ≤ exp t := by
    have hp := (μ.iid n).mass_pos (fun y => s ∘ y) i
    apply (log_le_iff_le_exp (mul_pos hr₀ hp)).mp
    rw [log_mul hr₀.ne' hp.ne']
    unfold t
    linarith only [hs,hc,neg_le_abs (μ.fluct (μ.info s) n i),abs_nonneg (μ.fluct (μ.info f) n i),
      abs_nonneg (μ.fluct (μ.info g) n i)]
  have hm := (μ.iid n).side_mass ν _ _ _ Z hq.le hr₀.le hz i
  have ht := ν.log_mean (fun h => (μ.iid n).mass (Z h) (Z h i))
    (fun h => (μ.iid n).mass_pos _ _) (show 0 < 3*exp t by positivity)
    (hm.trans (by linarith only [h₁,h₂,h₃]))
  rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at ht
  have hn (h) : (μ.iid n).info (Z h) i = (-1)*log ((μ.iid n).mass (Z h) (Z h i)) := by
    rw [info, neg_one_mul]
  rw [funext hn, E_mul]
  unfold t at ht
  linarith only [ht]

theorem side_compressed {q r δ : ℝ} (hn : 0 < (n:ℝ)) (hδ : 0 < δ) (hq : 0 < q) (hr₀ : 0 < r)
    (hs : n*(μ.H f-μ.H s) ≤ -log r)
    (hr : n*(μ.H f-μ.H g) ≤ -log q)
    (hf : μ.variance (μ.info f) ≤ n*δ^2)
    (hv : μ.variance (μ.info s) ≤ n*δ^2)
    (hg : μ.variance (μ.info g) ≤ n*δ^2)
    (hz : ν.TwoRates (fun y => f ∘ y) (fun y => g ∘ y) (fun y => s ∘ y) Z q r) :
    n*μ.H f - n*δ - n*δ - n*δ - log 3 ≤ ν.E (fun h => (μ.iid n).H (Z h)) := by
  have hi := (μ.iid n).E_mono (μ.side_info ν f g s Z hq hr₀ hs hr hz)
  rw [E_sub, E_sub, E_sub, E_sub, E_const, E_const, ← exchange (μ.iid n) ν (fun h => (μ.iid n).info (Z h))] at hi
  refine le_trans ?_ hi
  linarith only [μ.deviation n hn (μ.info f) hδ hf, μ.deviation n hn (μ.info g) hδ hg,
    μ.deviation n hn (μ.info s) hδ hv]

end Cond292.Law
