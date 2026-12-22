module

public import C3c.Lower.Independent

@[expose] public section

noncomputable section
namespace C3c.Law
open Finset
open scoped Classical
variable {α β δ ε : Type*} (μ : Law α)

/-- If Y determines the coarse information r(X), then disclosing X after Y
costs at most H(X)-H(r(X)). -/
theorem disclosure (X : α → β) (Y : α → δ) (r : β → ε) (q : δ → ε)
    (he : ∀ i ∈ μ.support, r (X i) = q (Y i)) :
    H μ (fun i => (X i,Y i)) ≤ H μ Y + H μ X - H μ (fun i => r (X i)) := by
  let p := μ.prob X
  let R := fun i => r (X i)
  let P := μ.prob R
  let L := fun z : β × δ => Real.log (P (r z.1)) - Real.log (p z.1)
  have h := μ.conditional_code (fun i => (X i,Y i)) Prod.snd L (by
    intro y hy
    simp only [mem_image, Function.comp_apply] at hy
    obtain ⟨j,hj,rfl⟩ := hy
    let y := Y j
    let s := (μ.support.image fun i => (X i,Y i)).filter (fun z => z.2 = y)
    have hj' : 0 < P (q y) := by
      unfold y
      rw [← he _ hj]
      exact μ.prob_pos R (mem_image_of_mem R hj)
    have inj : Set.InjOn Prod.fst (s : Set (β × δ)) := fun z hz w hw e =>
      Prod.ext e ((mem_filter.mp hz).2.trans (mem_filter.mp hw).2.symm)
    have hs : s.image Prod.fst ⊆ (μ.support.image X).filter (fun x => r x = q y) := by
      intro x hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
      simp only [s, mem_filter, mem_image] at hz
      obtain ⟨⟨i,hi,rfl⟩,e⟩ := hz
      exact mem_filter.mpr ⟨mem_image_of_mem X hi,(he i hi).trans (congrArg q e)⟩
    have hsum : ∑ x ∈ (μ.support.image X) with r x = q y, p x = P (q y) := by
      have ha := μ.avg_image X (fun x => if r x = q y then 1 else 0)
      change μ.avg (fun i => if R i = q y then 1 else 0) = _ at ha
      rw [← μ.prob_avg R (q y)] at ha
      simpa [sum_filter, mul_ite, p, P] using ha.symm
    have hle := sum_le_sum_of_subset_of_nonneg hs (f := p)
      (fun i hi _ => (μ.prob_pos X (mem_filter.mp hi).1).le)
    rw [hsum, sum_image inj] at hle
    have hb := (div_le_one hj').mpr hle
    rw [sum_div] at hb
    refine le_trans (le_of_eq ?_) hb
    refine sum_congr (by ext z; simp [s,y]) ?_
    intro z hz
    obtain ⟨hz,ez⟩ := mem_filter.mp hz
    simp only [mem_image] at hz
    obtain ⟨i,hi,rfl⟩ := hz
    have hz : r (X i) = q y := (he i hi).trans (congrArg q ez)
    have hp : 0 < p (X i) := μ.prob_pos X (mem_image_of_mem X hi)
    simp only [L, hz, neg_sub, Real.exp_sub, Real.exp_log hp, Real.exp_log hj'])
  apply le_of_mul_le_mul_right _ (Real.log_pos (by norm_num : (1:ℝ) < 2))
  change H μ (fun i => (X i,Y i)) * Real.log 2 ≤ H μ Y * Real.log 2 + _ at h
  unfold L at h
  rw [avg_sub] at h
  rw [sub_mul, add_mul, H_log (f := X), H_log (f := fun i => r (X i))]
  unfold p P R at h
  linarith
end C3c.Law
