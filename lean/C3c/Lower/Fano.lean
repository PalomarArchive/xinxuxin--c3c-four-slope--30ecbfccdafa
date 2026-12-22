module

public import C3c.Lower.Entropy

@[expose] public section

/-! L-Fano by a conditional binary prefix code. The error flag costs one bit
and the entire message is disclosed only on failure. -/
noncomputable section
namespace C3c.Lower
open Finset
open scoped Classical
variable {α β δ : Type*}

private theorem flag_cost (s : Finset β) (n : ℝ) (hn : 0 < n)
    (hs : (s.card : ℝ) ≤ n) (b : β) :
    ∑ i ∈ s, Real.exp (-(Real.log 2 + (if i = b then 0 else 1) * Real.log n)) ≤ 1 := by
  calc
    _ ≤ ∑ i ∈ s, ((if i = b then (1:ℝ)/2 else 0) + 1/(2*n)) := by
      apply sum_le_sum
      intro i _
      split
      · rw [zero_mul, add_zero, Real.exp_neg, Real.exp_log (by norm_num), one_div]
        exact le_add_of_nonneg_right (by positivity)
      · rw [one_mul, Real.exp_neg, Real.exp_add, Real.exp_log (by norm_num),
          Real.exp_log hn, zero_add, one_div]
    _ ≤ 1 := by
      rw [sum_add_distrib, sum_ite_eq', sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_one]
      have h : (s.card : ℝ)/(2*n) ≤ 1/2 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      split <;> linarith

def error (μ : Law α) (X : α → β) (Y : α → δ) (decode : δ → β) :=
  μ.avg fun i => if X i = decode (Y i) then (0 : ℝ) else 1

theorem fano (μ : Law α) (X : α → β) (Y : α → δ) (decode : δ → β)
    {B : ℝ} (hB : ((μ.support.image X).card : ℝ) ≤ 2 ^ B) :
    H μ X ≤ H μ Y + 1 + error μ X Y decode * B := by
  let f := fun a => (Y a, X a)
  let L := fun p : δ × β =>
    Real.log 2 + (if p.2 = decode p.1 then 0 else 1) * Real.log (2 ^ B)
  have h := μ.conditional_code f Prod.fst L (by
    intro d _
    let t := (μ.support.image f).filter (fun p => p.1 = d)
    have hs : t.image Prod.snd ⊆ μ.support.image X := by
      intro b hb
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (mem_filter.mp hp).1
      exact mem_image_of_mem X ha
    have hi : Set.InjOn Prod.snd (t : Set (δ × β)) := by
      intro p hp q hq e
      exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm) e
    have hcost := flag_cost _ (2^B) (by positivity)
      (le_trans (Nat.cast_le.mpr (card_le_card hs)) hB) (decode d)
    rw [sum_image hi] at hcost
    refine le_trans (le_of_eq ?_) hcost
    refine sum_congr (by ext p; simp [t]) ?_
    intro p hp
    dsimp [L]
    rw [(mem_filter.mp hp).2])
  have hxy : H μ X ≤ H μ f := μ.H_mono fun _ _ _ _ e => congrArg Prod.snd e
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  change H μ f * Real.log 2 ≤ H μ Y * Real.log 2 + μ.avg
    (fun i => Real.log 2 + (if X i = decode (Y i) then 0 else 1) * Real.log (2 ^ B)) at h
  simp_rw [Real.log_rpow (by norm_num : (0:ℝ) < 2), mul_comm (ite _ (0:ℝ) 1) _] at h
  rw [μ.avg_add, μ.avg_const, μ.avg_mul] at h
  refine hxy.trans (le_of_mul_le_mul_right ?_ h₂)
  unfold error
  linarith

end C3c.Lower
