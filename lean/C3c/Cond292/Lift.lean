module

public import C3c.Cond292.Noise

@[expose] public section

/-! Canonical residue representatives and independent integer noise. -/
noncomputable section
open Real Finset
namespace Cond292

variable {L : ℕ} {Ω : Type} (m : Moduli L) (R P : Ω → Vec L)

def Canonical : Prop := ∀ i j, 0 ≤ R i j ∧ R i j < (m j).val

variable {s : Finset (ℤ × ℤ)}
abbrev Samples (Ω : Type) (L : ℕ) (s : Finset (ℤ × ℤ)) := Ω × (Fin L → s)

def lift (f : ℤ × ℤ → ℤ) (z : Samples Ω L s) : Vec L :=
  fun j => R z.1 j + (m j).val * f (z.2 j).val

lemma lift_mod (f : ℤ × ℤ → ℤ) (z : Samples Ω L s) :
    residue m (lift m R f z) = residue m (R z.1) := by
  funext j
  change ((R z.1 j + (m j).val * f (z.2 j).val : ℤ) : ZMod (m j).val) = (R z.1 j : ZMod (m j).val)
  simp

lemma lift_scaled (f : ℤ × ℤ → ℤ) (z : Samples Ω L s) (j : Fin L) :
    scaled m (lift m R f) j z = scaled m R j z.1 + (f (z.2 j).val : ℝ) := by
  have hm : (0:ℝ) < (m j).val := by exact_mod_cast (m j).property
  unfold scaled lift
  push_cast
  field_simp

lemma Canonical.small (h : Canonical m R) (i : Ω) (j : Fin L) :
    |scaled m R j i| ≤ 1 := by
  have hm : (0:ℝ) < (m j).val := by exact_mod_cast (m j).property
  have h₁ : 0 ≤ (R i j:ℝ) := by exact_mod_cast (h i j).1
  have h₂ : (R i j:ℝ) < (m j).val := by exact_mod_cast (h i j).2
  rw [scaled, abs_of_nonneg (by positivity), div_le_iff₀ hm]
  linarith

lemma Canonical.unique (h : Canonical m R) (i k : Ω)
    (he : residue m (R i) = residue m (R k)) : R i = R k := by
  funext j
  have hx : (R i j : ZMod (m j).val) = R k j := congrFun he j
  have h₁ := h i j
  have h₂ := h k j
  rcases lt_trichotomy (R i j) (R k j) with hlt|heq|hgt
  · have := Int.le_of_dvd (sub_pos.mpr hlt) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hx)
    omega
  · exact heq
  · have := Int.le_of_dvd (sub_pos.mpr hgt) ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hx.symm)
    omega

lemma lift_decode (hR : Canonical m R) (hP : Canonical m P) (z w : Samples Ω L s) :
    (lift m R Prod.fst z, lift m P Prod.snd z) = (lift m R Prod.fst w, lift m P Prod.snd w) ↔
      ((residue m (R z.1),residue m (P z.1)), z.2) =
      ((residue m (R w.1),residue m (P w.1)), w.2) := by
  constructor
  · intro h
    obtain ⟨hx,hy⟩ := Prod.mk.inj h
    have hx' := congrArg (residue m) hx
    have hy' := congrArg (residue m) hy
    rw [lift_mod, lift_mod] at hx' hy'
    refine Prod.ext (Prod.ext hx' hy') (funext fun j => Subtype.ext (Prod.ext ?_ ?_))
    · have hh := congrFun hx j
      simp only [lift, Canonical.unique m R hR _ _ hx', add_right_inj] at hh
      exact mul_left_cancel₀ (by exact_mod_cast (m j).property.ne' : ((m j).val:ℤ) ≠ 0) hh
    · have hh := congrFun hy j
      simp only [lift, Canonical.unique m P hP _ _ hy', add_right_inj] at hh
      exact mul_left_cancel₀ (by exact_mod_cast (m j).property.ne' : ((m j).val:ℤ) ≠ 0) hh
  · intro h
    obtain ⟨hh,hz⟩ := Prod.mk.inj h
    obtain ⟨hx,hy⟩ := Prod.mk.inj hh
    unfold lift
    rw [Canonical.unique m R hR _ _ hx, Canonical.unique m P hP _ _ hy, hz]

variable [Fintype Ω] (μ : Law Ω) (ν : Law (Fin L → s))

lemma lifted_A1 (h : μ.A1 m R) :
    (μ.pair ν).A1 m (lift m R Prod.fst) := by
  have he : (residue m ∘ lift (s := s) m R Prod.fst) =
      fun z => (residue m ∘ R) z.1 := funext (lift_mod m R Prod.fst)
  rw [Law.A1, he, Law.pair_H_left]
  exact h

lemma lift_joint (hR : Canonical m R) (hP : Canonical m P) :
    (μ.pair ν).quotientJ m (lift m R Prod.fst) (lift m P Prod.snd) =
      (μ.pair ν).E fun z => -log (ν.w z.2) := by
  simp only [Law.quotientJ, Law.profile, Law.resProfile, Function.comp_apply, lift_mod]
  let F i := (residue m (R i), residue m (P i))
  rw [(μ.pair ν).H_eq (lift_decode m R P hR hP), μ.pair_H_left ν F]
  exact μ.pair_info ν F

end Cond292
