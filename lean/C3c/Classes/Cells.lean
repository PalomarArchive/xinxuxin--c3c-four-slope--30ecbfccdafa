module

public import C3c.Classes.Entropy

/-! Deterministic part of the common-cell argument. A cell of N edges
has a retained subset of q edges, enumerated without repetition by Fin q.
X codes the chosen test. D codes the targets in the original cell. -/

@[expose] public section

noncomputable section
namespace C3c.Classes
open Real Filter Topology
open scoped Classical

lemma log₂_mono {x y : ℝ} (hx : 0 < x) (h : x ≤ y) : log₂ x ≤ log₂ y :=
  div_le_div_of_nonneg_right (log_le_log hx h) (log_pos (by norm_num)).le

lemma log₂_div {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log₂ (x/y) = log₂ x - log₂ y := by
  unfold log₂
  rw [log_div hx.ne' hy.ne', sub_div]

structure Cell where
  n : ℕ
  N : ℕ
  q : ℕ
  targets : ℕ
  hn : 0 < n
  hq : 0 < q
  hN : q ≤ N
  X : Fin q → ℕ
  D : Fin q → Fin targets
  M : ℝ

namespace Cell
variable (c : Cell)

def uniform : Law (Fin c.q) where
  p _ := 1 / c.q
  pos _ := by have := c.hq; positivity
  total := by
    have h : (c.q : ℝ) ≠ 0 := by exact_mod_cast c.hq.ne'
    simp [h]

def R := log₂ c.q / c.n
def test := c.M / c.n
def out := c.uniform.H c.D / c.n

def fibre (i : Fin c.q) := (Finset.univ.filter fun j => c.X j = c.X i).card

def bad (a : ℝ) := Finset.univ.filter (fun i => a < log₂ (c.fibre i) / c.n)

lemma fibre_pos (i : Fin c.q) : 0 < c.fibre i :=
  Finset.card_pos.mpr ⟨i, by simp⟩

lemma mass_fibre (i : Fin c.q) : c.uniform.mass c.X (c.X i) = (c.fibre i : ℝ) / c.q := by
  simp [Law.mass, uniform, fibre, ← Finset.sum_filter, div_eq_mul_inv]

lemma info (i : Fin c.q) :
    -log₂ (c.uniform.mass c.X (c.X i)) / c.n = c.R - log₂ (c.fibre i) / c.n := by
  have hq := c.hq
  have hi := c.fibre_pos i
  rw [mass_fibre, log₂_div (by positivity) (by positivity), neg_sub, sub_div]
  rfl

lemma output_joint : c.out ≤ c.R := by
  have hn := c.hn
  have hq := c.hq
  have h : c.uniform.H c.D ≤ c.uniform.H id := c.uniform.mono fun _ _ he => congrArg c.D he
  let _ : NeZero c.q := ⟨hq.ne'⟩
  have ht := h.trans (c.uniform.H_le_card id)
  rw [Fintype.card_fin] at ht
  exact div_le_div_of_nonneg_right ht (by positivity)

lemma output_target : c.out ≤ log₂ c.targets / c.n := by
  have hn := c.hn
  let _ : Nonempty (Fin c.targets) := ⟨c.D ⟨0,c.hq⟩⟩
  have h := c.uniform.H_le_card c.D
  rw [Fintype.card_fin] at h
  exact div_le_div_of_nonneg_right h (by positivity)

lemma test_lower {a ε : ℝ} (hm : c.uniform.H c.X ≤ c.M) (he : ε ≤ 1)
    (hb : ((c.bad a).card : ℝ) ≤ ε * c.q) :
    (1-ε) * (c.R-a) ≤ c.test := by
  have hn : (0 : ℝ) < c.n := by exact_mod_cast c.hn
  have hq : (0 : ℝ) < c.q := by exact_mod_cast c.hq
  have hi (i : Fin c.q) : 0 ≤ -log₂ (c.uniform.mass c.X (c.X i)) / c.n := by
    rw [info]
    have hf : c.fibre i ≤ c.q := by
      simpa [fibre] using (Finset.card_filter_le Finset.univ (fun j => c.X j = c.X i))
    apply sub_nonneg.mpr
    exact div_le_div_of_nonneg_right (log₂_mono (by exact_mod_cast c.fibre_pos i)
      (by exact_mod_cast hf)) hn.le
  have h₁ : (1 - ((c.bad a).card : ℝ) / c.q) * (c.R-a) ≤ c.test := by
    let f := fun i => (if i ∈ c.bad a then (0:ℝ) else 1/c.q) * (c.R-a)
    have hf : (∑ i, f i) = (1 - ((c.bad a).card : ℝ) / c.q) * (c.R-a) := by
      have e (i : Fin c.q) : (if i ∈ c.bad a then (0:ℝ) else 1/c.q) =
          1/c.q - (if i ∈ c.bad a then (1:ℝ)/c.q else 0) := by split <;> simp
      simp only [f,e,← Finset.sum_mul,Finset.sum_sub_distrib,← Finset.sum_filter]
      simp [hq.ne',div_eq_mul_inv]
    rw [← hf]
    refine le_trans ?_ (div_le_div_of_nonneg_right hm hn.le)
    unfold Law.H
    simp only [div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    change f i ≤ c.uniform.p i * -log₂ (c.uniform.mass c.X (c.X i)) * (c.n : ℝ)⁻¹
    rw [mul_assoc, ← div_eq_mul_inv]
    by_cases h : i ∈ c.bad a
    · simp only [f, ite_eq_left h, zero_mul]
      exact mul_nonneg (c.uniform.pos i).le (hi i)
    · simp only [f, ite_eq_right h, info]
      apply mul_le_mul_of_nonneg_left _ (c.uniform.pos i).le
      simp [bad] at h
      exact sub_le_sub_left h _
  by_cases h : a ≤ c.R
  · exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left
      ((div_le_iff₀ hq).mpr hb) _) (sub_nonneg.mpr h)) h₁
  · have htest : 0 ≤ c.test := by
      refine le_trans ?_ (div_le_div_of_nonneg_right hm hn.le)
      unfold Law.H
      apply div_nonneg _ hn.le
      exact Finset.sum_nonneg fun i _ => mul_nonneg (c.uniform.pos i).le
        (by simpa using (le_div_iff₀ hn).mp (hi i))
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr he)
      (sub_nonpos.mpr (le_of_not_ge h))) htest

/-- The three eventual counts in log units, plus the subexponential retention
condition. Restriction can only shrink a fibre and its exceptional set. -/
def Counts (P : Profile) (b η : ℝ) : Prop :=
  P.J - 2*b - η ≤ log₂ c.N / c.n ∧
  log₂ c.targets / c.n ≤ max (P.D-b) 0 + η ∧
  (let E := c.bad (max (P.J-P.M-b) 0 + η)
   0 < E.card → log₂ E.card / c.n ≤ log₂ c.N / c.n - η/4) ∧
  log₂ c.N / c.n - η/8 ≤ c.R

lemma exceptional {a η : ℝ} (hη : 0 < η) (hn : -log₂ η ≤ (c.n:ℝ)*(η/8))
    (hb : 0 < (c.bad a).card → log₂ (c.bad a).card / c.n ≤ c.R - η/8) :
    ((c.bad a).card : ℝ) ≤ η*c.q := by
  have hq := c.hq
  by_contra! h
  have h' := hb (by exact_mod_cast (show (0:ℝ) < (c.bad a).card by
    exact lt_trans (by positivity) h))
  have he := (div_le_iff₀ (show (0:ℝ) < c.n by exact_mod_cast c.hn)).mp h'
  unfold R at he
  rw [sub_mul, div_mul_cancel₀ _ (by exact_mod_cast c.hn.ne')] at he
  have hh : log₂ (η*c.q) < log₂ (c.bad a).card :=
    div_lt_div_of_pos_right (log_lt_log (by positivity) h) (log_pos (by norm_num))
  have hlog : log₂ (η*c.q) = log₂ η + log₂ c.q := by
    unfold log₂
    rw [log_mul hη.ne' (by positivity), add_div]
  linarith

end Cell
end C3c.Classes
