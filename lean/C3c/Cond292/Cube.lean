module

public import C3c.Cond292.Cells
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section

/-! The cube-noise identity, separate from the direct cell comparison.
Half-open cells remove boundary overlaps without changing Lebesgue integrals. -/
noncomputable section
open MeasureTheory Real Set
open scoped Classical
namespace Cond292

variable {L : ℕ} (m : Moduli L)

def cube (x : Vec L) : Set (Fin L → ℝ) :=
  Set.univ.pi fun j => cell ((x j : ℝ) / (m j).val)

lemma cube_volume (x : Vec L) : volume (cube m x) = 1 := by
  have he (y : ℝ) : volume (cell y) = 1 := by
    rw [cell, volume_Ioc, show y + 1/2 - (y-1/2) = 1 by ring, ENNReal.ofReal_one]
  rw [cube, volume_pi_pi]
  simp only [he, Finset.prod_const_one]

lemma cube_unique {x y : Vec L} {z : Fin L → ℝ} (hr : residue m x = residue m y)
    (hx : z ∈ cube m x) (hy : z ∈ cube m y) : x = y := by
  ext j
  by_contra hn
  have hd := cell_disjoint (m j).property 0 (x j) (y j) (congrFun hr j) hn
  simp only [sub_zero] at hd
  exact Set.disjoint_left.mp hd (hx j (mem_univ j)) (hy j (mem_univ j))

namespace Law
variable {Ω : Type} [Fintype Ω] (μ : Law Ω) (U : Ω → Vec L)

/-- Conditional mixture of translates of the uniform unit cube density. -/
def cubeDensity (r : Res m) (z : Fin L → ℝ) :=
  (∑ k, if residue m (U k) = r ∧ z ∈ cube m (U k) then μ.w k else 0) /
    μ.mass (residue m ∘ U) r

lemma cube_density_on {i : Ω} {z : Fin L → ℝ} (hz : z ∈ cube m (U i)) :
    μ.cubeDensity m U (residue m (U i)) z =
      μ.mass U (U i) / μ.mass (residue m ∘ U) (residue m (U i)) := by
  unfold cubeDensity
  congr 1
  rw [mass, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases h : U k = U i
  · simp [h, hz]
  · have hn : ¬(residue m (U k) = residue m (U i) ∧ z ∈ cube m (U k)) :=
      fun e => h (cube_unique m e.1 e.2 hz)
    simp [h, hn]

/-- C3. Conditional differential entropy evaluated as expected negative log density. -/
theorem cube_identity :
    (μ.E fun i => ∫ z in cube m (U i), -log (μ.cubeDensity m U (residue m (U i)) z)) =
      μ.cond U (residue m ∘ U) := by
  rw [μ.cond_map U (residue m), H, H, ← E_sub]
  apply congrArg μ.E
  funext i
  have hp : 0 < μ.mass (residue m ∘ U) (residue m (U i)) := μ.mass_pos (residue m ∘ U) i
  calc
    _ = ∫ _z in cube m (U i),
        -log (μ.mass U (U i) / μ.mass (residue m ∘ U) (residue m (U i))) := by
      apply setIntegral_congr_fun (MeasurableSet.univ_pi fun _ => measurableSet_Ioc)
      intro z hz
      exact congrArg (fun t => -log t) (μ.cube_density_on m U hz)
    _ = _ := by
      rw [setIntegral_const, Measure.real, cube_volume, ENNReal.toReal_one, one_smul,
        log_div (μ.mass_pos U i).ne' hp.ne']
      simp only [Function.comp_apply]
      ring

end Law
end Cond292
