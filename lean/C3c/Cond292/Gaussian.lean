module

public import C3c.Cond292.Cells
public import C3c.Cond292.Moments

@[expose] public section

/-! C4. Gaussian comparison for all nonzero integer rows and for the joint.
For the latter use the first coordinate and the regression residual.
The predictor can depend on the entire first vector. -/
noncomputable section
open Real Finset
namespace Cond292.Law
variable {Ω : Type} [Fintype Ω] {L : ℕ} (hL : 0 < L)
  (μ : Law Ω) (m : Moduli L) (S T : Ω → Vec L)

include hL

theorem quotient_bound (l : Row) (hl : 1 ≤ (l.1:ℝ)^2 + (l.2:ℝ)^2) :
    μ.quotient m S T l ≤ L * (μ.sigma m S T).g l := by
  let c (j : Fin L) (_ : Ω) :=
    (l.1:ℝ)*μ.E (scaled m S j) + (l.2:ℝ)*μ.E (scaled m T j)
  obtain ⟨hv, he⟩ := μ.form_bound hL m S T _ _ hl
  apply μ.cond_gaussian m (readout S T l) (residue m ∘ readout S T l) c _ hv
    (fun _ _ _ _ => rfl) (fun _ _ h => h)
  refine le_trans (le_of_eq (congrArg (· + (L:ℝ) * (1/12)) ?_)) he
  unfold energy
  refine sum_congr rfl fun j _ => ?_
  unfold E
  refine sum_congr rfl fun i _ => ?_
  apply congrArg (μ.w i * ·)
  simp [readout, scaled, center, c]
  ring

theorem gap_nonneg (l : Row) (hl : 1 ≤ (l.1:ℝ)^2 + (l.2:ℝ)^2) :
    0 ≤ μ.gap m S T l :=
  sub_nonneg.mpr (μ.quotient_bound hL m S T l hl)

lemma conditional_regression :
    let C := μ.sigma m S T
    μ.cond T (fun i => (S i, residue m (T i))) ≤ L * normal (C.det / C.a) := by
  let C := μ.sigma m S T
  let c (j : Fin L) (i : Ω) :=
    μ.E (scaled m T j) + (C.c/C.a)*μ.center (scaled m S j) i
  obtain ⟨hv, he⟩ := μ.regression hL m S T
  apply μ.cond_gaussian m T _ c _ hv _ (fun _ _ h => (Prod.mk.inj h).2)
  · refine le_trans (le_of_eq (congrArg (· + (L:ℝ) * (1/12)) ?_)) he
    unfold energy
    refine sum_congr rfl fun j _ => ?_
    unfold E
    refine sum_congr rfl fun i _ => ?_
    dsimp only [c, center, C]
    ring
  · intro j i k h
    have hs := (Prod.mk.inj h).1
    simp [c, center, scaled, hs]

lemma normal_joint :
    let C := μ.sigma m S T
    normal C.a + normal (C.det / C.a) = C.gJ := by
  have ha := μ.sigma_a hL m S T
  have hd := μ.sigma_det hL m S T
  have hc : (2 * π * exp 1) ≠ 0 := by positivity
  dsimp only [normal, Cov.gJ]
  rw [log_mul hc ha.ne', log_mul hc (div_pos hd ha).ne', log_div hd.ne' ha.ne']
  ring

theorem joint_bound : μ.quotientJ m S T ≤ L * (μ.sigma m S T).gJ := by
  let G i := (residue m (S i), residue m (T i))
  let F i := (S i, residue m (T i))
  have hs := μ.quotient_bound hL m S T sRow (by norm_num [sRow])
  have hs' : μ.cond S (residue m ∘ S) ≤ L * normal (μ.sigma m S T).a := by
    simpa [quotient, readout, sRow, Cov.g, Cov.quad, normal] using hs
  have hc := μ.cond_le S G (residue m ∘ S) (fun i j h => congrArg Prod.fst h)
  have ht : μ.cond T F ≤ L * normal ((μ.sigma m S T).det / (μ.sigma m S T).a) :=
    μ.conditional_regression hL m S T
  have he : μ.H (fun i => (S i, G i)) = μ.H F := by
    apply μ.H_eq
    intro i j
    simp only [G, F, Prod.mk.injEq]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1, congrArg (residue m) h.1,h.2⟩⟩
  have hf : μ.H (fun i => (T i, F i)) = μ.H (fun i => (S i, T i)) := by
    apply μ.H_eq
    intro i j
    simp only [F, Prod.mk.injEq]
    exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,congrArg (residue m) h.2⟩⟩
  have h := hc.trans hs'
  unfold cond at h ht
  rw [he] at h
  rw [hf] at ht
  change μ.H (fun i => (S i,T i)) - μ.H G ≤ _
  rw [← μ.normal_joint hL m S T, mul_add]
  linarith only [h, ht]

end Cond292.Law
