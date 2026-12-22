module

public import C3c.Cond292.Coding

@[expose] public section

/-! Use cube block lengths n = k³, so the sublinear overhead n^(2/3)
is exactly k². The row budgets below convert both ceilings to nats. -/
noncomputable section
open Real
namespace Cond292.Mixed.Split

def budget (k : ℕ) := (↑(k^3) : ℝ)*e₀/2 + (k:ℝ)^2*log 2
def rowsTwo (k : ℕ) := ⌈budget k / log 2⌉₊
def rowsFive (k : ℕ) := ⌈budget k / log 5⌉₊

lemma long_exists (N : ℕ) : ∃ k : ℕ, N ≤ k^3 ∧ Long (k^3) ∧
    (k:ℝ)^2 ≤ (↑(k^3):ℝ)*δ := by
  have hd : 0 < δ := by norm_num [δ, ε]
  let V := fun {Y : Type} (f : Letter → Y) => table.variance (table.info f)
  let v := max (max (V D) (V F)) (max (V J) (max (V P) (V C)))
  obtain ⟨k,hk⟩ := exists_nat_gt (max (N:ℝ) (max (3/δ) (v/δ^2)))
  simp only [max_lt_iff] at hk
  have hk' : 0 < k := Nat.zero_lt_of_lt (by exact_mod_cast hk.1 : N < k)
  have h₁ := (div_lt_iff₀ hd).mp hk.2.1
  have h₂ : (k:ℝ) ≤ ↑(k^3) := by exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) k
  have hv := ((div_lt_iff₀ (pow_pos hd 2)).mp hk.2.2).le.trans
    (mul_le_mul_of_nonneg_right h₂ (sq_nonneg δ))
  simp only [v,max_le_iff] at hv
  refine ⟨k,by exact_mod_cast (hk.1.le.trans h₂), ⟨by positivity, ?_,
    hv.1.1,hv.1.2,hv.2.1,hv.2.2.1,hv.2.2.2⟩, ?_⟩
  · exact h₁.le.trans (mul_le_mul_of_nonneg_right h₂ hd.le)
  · push_cast
    nlinarith only [mul_le_mul_of_nonneg_left (show 1 ≤ (k:ℝ)*δ by linarith) (sq_nonneg (k:ℝ))]

lemma rounded {z t : ℝ} (hz : 0 ≤ z) (ht : 0 < t) :
    z ≤ (⌈z/t⌉₊ : ℝ)*t ∧ (⌈z/t⌉₊ : ℝ)*t ≤ z+t := by
  refine ⟨(div_le_iff₀ ht).mp (Nat.le_ceil _), ?_⟩
  have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hz ht.le)) ht
  rw [add_mul,div_mul_cancel₀ _ ht.ne',one_mul] at h
  exact h.le

lemma heights {k : ℕ} (hn : Long (k^3)) (ht : (k:ℝ)^2 ≤ (↑(k^3):ℝ)*δ) :
    let n := k^3
    let m := rowsTwo k
    let l := rowsFive k
    n*e₀ ≤ m*log 2 + l*log 5 ∧ n*(e₀/2) ≤ l*log 5 ∧
      m*log 2 + l*log 5 ≤ n*(e₀+ε) ∧ m ≤ n ∧ n+l ≤ ⌈γ*n⌉₊ := by
  intro n m l
  have he : 0 < e₀ ∧ e₀+ε ≤ 0.04 := by
    unfold e₀ ε
    constructor <;> linarith only [HD.1,HD.2,HF.1,HF.2]
  have h₂ : 0.5 < log 2 := by linarith only [two.1]
  have h₅ : 0.5 < log 5 := h₂.trans (log_lt_log (by norm_num) (by norm_num))
  have hn' : (0:ℝ) < n := hn.pos
  have hx : (0:ℝ) ≤ (k:ℝ)^2*log 2 := mul_nonneg (sq_nonneg _) (by linarith)
  have hv : (n:ℝ)*e₀/2 ≤ budget k := le_add_of_nonneg_right hx
  have hb := (div_pos (mul_pos hn' he.1) (by norm_num : (0:ℝ) < 2)).le.trans hv
  have hm : budget k ≤ m*log 2 ∧ (m:ℝ)*log 2 ≤ budget k + log 2 := rounded hb (by linarith)
  have hl : budget k ≤ l*log 5 ∧ (l:ℝ)*log 5 ≤ budget k + log 5 := rounded hb (by linarith)
  have hU : budget k ≤ n*e₀/2 + n*δ :=
    add_le_add le_rfl ((mul_le_of_le_one_right (sq_nonneg _) (by linarith only [two.2])).trans ht)
  have ho : 3 ≤ (n:ℝ)*δ := hn.overhead
  have hc : (m:ℝ)*log 2 + l*log 5 ≤ n*(e₀+ε) := by
    unfold δ at ho hU
    linarith only [hm.2,hl.2,hU,ho,two.2,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
  have ht' := hc.trans (mul_le_mul_of_nonneg_left he.2 hn'.le)
  have ha := mul_le_mul_of_nonneg_left h₂.le (Nat.cast_nonneg m)
  have hb' := mul_le_mul_of_nonneg_left h₅.le (Nat.cast_nonneg l)
  refine ⟨by linarith only [hm.1,hl.1,hv], by linarith only [hl.1,hv], hc, ?_, ?_⟩
  · exact_mod_cast (show (m:ℝ) ≤ n by linarith only [hn',ht',ha,hb',Nat.cast_nonneg (α := ℝ) l])
  · have hx' : (n:ℝ)+l ≤ γ*n := by
      unfold γ
      linarith only [hn',ht',ha,hb',Nat.cast_nonneg (α := ℝ) m]
    exact_mod_cast hx'.trans (Nat.le_ceil _)

end Cond292.Mixed.Split
