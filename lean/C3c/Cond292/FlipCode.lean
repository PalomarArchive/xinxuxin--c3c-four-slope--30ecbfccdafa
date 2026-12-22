module

public import C3c.Cond292.FlipDigits

@[expose] public section

/-! One checksum suffices because the first n coordinates of the target
recover the unflipped string. A changed mask then changes a digit by ±2. -/
noncomputable section
open Real Finset
open scoped Classical
namespace Cond292.Flip
variable {n k M : ℕ} [NeZero M]

omit [NeZero M] in
lemma recover {x y : Sample n k} (h : Key n M) (he : output h y = output h x) :
    y.1 = x.1 := by
  funext i
  have hh : (target y i : ZMod 2) = target x i := congrArg (fun z => z.1 i) he
  have ht (z : Sample n k) : (target z i : ZMod 2) = bit (z.1 i) := by
    simp only [target,Pi.sub_apply,Pi.smul_apply,Function.comp_apply]
    simp only [two_smul,← two_mul,
      Int.cast_sub,Int.cast_mul,Int.cast_ofNat,show (2:ZMod 2) = 0 by decide,zero_mul,sub_zero]
  rw [ht,ht] at hh
  exact (show ∀ a b : Bool, (bit a : ZMod 2) = bit b → a = b by decide) _ _ hh

lemma changed {x y : Sample n k} (hne : y ≠ x) (he : y.1 = x.1) :
    ∃ i, target y i - target x i = 2 ∨ target y i - target x i = -2 := by
  have h : ∃ i, ¬ (i ∈ y.2.val ↔ i ∈ x.2.val) := by
    by_contra! hi
    exact hne (Prod.ext he (Subtype.ext (Finset.ext hi)))
  obtain ⟨i,hi⟩ := h
  refine ⟨i,?_⟩
  simp only [target, Pi.sub_apply, Pi.smul_apply, Function.comp_apply, flipped, he, changeBit]
  by_cases hy : i ∈ y.2.val <;> by_cases hx : i ∈ x.2.val <;>
    cases hb : x.1 i <;> simp [hy,hx,bit] at hi ⊢

lemma collision {x y : Sample n k} (hu : ∃ u : ZMod M, 2*u = 1)
    (hne : y ≠ x) (he : y.1 = x.1) :
    ((Hash.flat (Key n M)).E fun h => if output h y = output h x then 1 else 0) ≤ (M:ℝ)⁻¹ := by
  let f (h : Key n M) := (output h y).2 - (output h x).2
  have hf (h) : f h = ∑ i, ((target y i - target x i : ℤ) : ZMod M)*h i := by
    simp only [f,output,project,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Int.cast_sub,
      sub_mul,sum_sub_distrib]
  obtain ⟨i,hi⟩ := changed hne he
  obtain ⟨u,hu⟩ := hu
  have hv : ∃ v : ZMod M, ((target y i - target x i : ℤ) : ZMod M)*v = 1 := by
    rcases hi with h | h
    · exact ⟨u,by simpa [h] using hu⟩
    · exact ⟨-u,by simpa [h] using hu⟩
  obtain ⟨v,hv⟩ := hv
  have trans (b : ZMod M) : ∃ t, ∀ h, f (h+t) = f h + b := by
    let t : Key n M := fun j => if i = j then v*b else 0
    have ht : f t = b := by
      rw [hf]
      simp only [t,mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true,← mul_assoc,hv,one_mul]
    refine ⟨t,fun h => ?_⟩
    rw [← ht,hf,hf,hf]
    simp only [Pi.add_apply,mul_add,sum_add_distrib]
  have hb := Hash.balanced f trans
  rw [ZMod.card] at hb
  apply le_trans _ hb.le
  apply Law.E_mono
  intro h
  split
  · next hh => simp [f,hh]
  · split <;> norm_num

lemma separates (hu : ∃ u : ZMod M, 2*u = 1) :
    (Hash.flat (Key n M)).SeparatesWith (id : Sample n k → _) Prod.fst output (M:ℝ)⁻¹ := by
  intro x y hne
  split
  · next he =>
    apply le_trans _ (collision hu hne he)
    apply Law.E_mono
    intro h
    by_cases hh : output h y = output h x <;> simp [hh]
  · next he =>
    apply le_trans _ ((Hash.flat (Key n M)).E_const 0).le
    apply Law.E_mono
    intro h
    split
    · next hh => exact (he (recover h hh)).elim
    · exact le_rfl

variable [Nonempty (Mask n k)]

lemma mean_bound (hu : ∃ u : ZMod M, 2*u = 1) (hm : n.choose k ≤ M)
    (i : Sample n k) :
    let μ := Hash.flat (Sample n k)
    ((Hash.flat (Key n M)).E fun h => μ.mass (output h) (output h i)) ≤
      2 * (Fintype.card (Sample n k) : ℝ)⁻¹ := by
  let μ := Hash.flat (Sample n k)
  let a := (Fintype.card (Sample n k) : ℝ)⁻¹
  have hi : μ.mass id (id i) = a := by rw [Law.mass_E]; simp [Law.E,μ,Hash.flat,a]
  have hf : μ.mass Prod.fst i.1 = (n.choose k:ℝ)*a := by
    rw [Law.mass_E,Law.E,Fintype.sum_prod_type]
    simp [μ,Hash.flat,a]
  have hc : 0 < (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)
  have hw : (M:ℝ)⁻¹ * (n.choose k:ℝ) ≤ 1 := by
    rw [inv_mul_le_iff₀ hc, mul_one]
    exact_mod_cast hm
  apply le_trans (μ.mean_mass _ _ _ _ (by positivity) (separates hu) i)
  rw [hi,hf,← mul_assoc]
  change a + _ ≤ 2*a
  rw [two_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_left (by unfold a; positivity) hw)

theorem key_exists (hu : ∃ u : ZMod M, 2*u = 1) (hm : n.choose k ≤ M) :
    ∃ h : Key n M, n*log 2 + log (n.choose k) - log 2 ≤
      (Hash.flat (Sample n k)).H (output h) := by
  let μ := Hash.flat (Sample n k)
  let ν := Hash.flat (Key n M)
  let a := (Fintype.card (Sample n k) : ℝ)⁻¹
  have hl (i) : ν.E (fun h => log (μ.mass (output h) (output h i))) ≤ log (2*a) :=
    ν.log_mean _ (fun h => μ.mass_pos (output h) i) (by unfold a; positivity) (mean_bound hu hm i)
  have he := μ.E_mono hl
  rw [Law.E_const, ← Law.exchange μ ν (fun h i => log (μ.mass (output h) (output h i)))] at he
  obtain ⟨h,hh⟩ := ν.E_some _ _ he
  have he' : μ.H (output h) = -μ.E (fun i => log (μ.mass (output h) (output h i))) := by
    simp [Law.H,Law.E]
  have hc : 0 < (n.choose k:ℝ) := by rw [← mask_card]; positivity
  have ha : log (2*a) = log 2 - (n*log 2 + log (n.choose k)) := by
    unfold a
    rw [log_mul (by norm_num) (by positivity),log_inv]
    rw [Fintype.card_prod,mask_card,Nat.cast_mul,log_mul (by positivity) hc.ne']
    simp [Bit,log_pow,sub_eq_add_neg]
  refine ⟨h,?_⟩
  change _ ≤ μ.H (output h)
  rw [he']
  linarith only [hh,ha]

end Cond292.Flip
