module

public import C3c.Classes.Selection
public import C3c.Classes.Product

/-! Transfer through the limiting profiles. Only two shift-invariant
differences have to converge. The limit constructor records that hypothesis
explicitly. It does not assert entropy convergence for a particular mesh. -/

@[expose] public section

noncomputable section
namespace C3c.Classes
open Filter Topology

inductive LimitingRate : Profile → ℝ → Prop
  | cell {P r} (h : TypeRate P r) : LimitingRate P r
  | limit {P : Profile} {r : ℝ} (Q : ℕ → Profile) (x : ℕ → ℝ)
      (seq : ∀ i, LimitingRate (Q i) (x i))
      (hd : Tendsto (fun i => (Q i).D - (Q i).M) atTop (𝓝 (P.D-P.M)))
      (hj : Tendsto (fun i => (Q i).J - 2*(Q i).M) atTop (𝓝 (P.J-2*P.M)))
      (hr : Tendsto x atTop (𝓝 r)) : LimitingRate P r

lemma LimitingRate.le {P : Profile} {r C : ℝ} (h : LimitingRate P r)
    (h₁ : 1 ≤ C) (h₂ : C ≤ 2)
    (hs : (2-C)*(P.D-P.M)+(C-1)*(P.J-2*P.M) < 0) : r ≤ C := by
  induction h with
  | cell h => exact h.le (by unfold supportsRate; linarith) h₁ h₂
  | limit Q x _ hd hj hr ih =>
    apply le_of_tendsto hr
    have ht := (hd.const_mul (2-C)).add (hj.const_mul (C-1))
    filter_upwards [ht.eventually (gt_mem_nhds hs)] with i hi
    exact ih i hi

lemma LimitingRate.parent {P : Profile} {r : ℝ} (h : LimitingRate P r)
    (hd : P.M < P.D) (hj : P.J < 2*P.M) : r ≤ P.rate := by
  have hp : 0 < P.M+P.D-P.J := by linarith
  have h₂ : P.rate < 2 := (div_lt_iff₀ hp).mpr (by linarith)
  by_contra! hr
  obtain ⟨C,hc,hc'⟩ := exists_between (lt_min hr h₂)
  have h₁ := (support_at_rate hd hj).2.1.trans hc.le
  have hs := (div_lt_iff₀ hp).mp hc
  exact (not_le.mpr (lt_min_iff.mp hc').1)
    (h.le h₁ (lt_min_iff.mp hc').2.le (by linarith only [hs]))

lemma LimitingRate.lift {w : Weights} (hw : w.admissible) {P : Profile} {m : ℕ}
    {u v K r : ℝ} (hm : 1 ≤ m) (hR : w.L P ≤ K*m) (hG : w.L (gaussian u v) < -K)
    (h : LimitingRate (C3c.Classes.lift P m u v) r) : r ≤ (1+2*w.r)/(1+w.r) := by
  let Q := C3c.Classes.lift P m u v
  have he : w.L Q = w.L P + m*w.L (gaussian u v) := by
    simp only [Weights.L, Q, C3c.Classes.lift]
    ring
  have hp : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
  have hl : w.L Q < 0 := by linarith only [he,hR,mul_lt_mul_of_pos_left hG hp]
  obtain ⟨hr,ha,hb,hc,hd,hs⟩ := hw
  have hpos : 0 < 1+w.r := by positivity
  have hs₁ : Q.s ≤ Q.M := le_max_of_le_left (le_max_left ..)
  have hs₂ : Q.t ≤ Q.M := le_max_of_le_left (le_max_right ..)
  have hs₃ : Q.plus ≤ Q.M := le_max_of_le_right (le_max_left ..)
  have hs₄ : Q.minus ≤ Q.M := le_max_of_le_right (le_max_right ..)
  apply h.le ((le_div_iff₀ hpos).mpr (by linarith only [hr]))
    ((div_le_iff₀ hpos).mpr (by linarith only [hr]))
  change (2-_) * (Q.D-Q.M) + (_-1) * (Q.J-2*Q.M) < 0
  field_simp
  unfold Weights.L at hl
  linarith only [hl, mul_le_mul_of_nonneg_left hs₁ ha, mul_le_mul_of_nonneg_left hs₂ hb,
    mul_le_mul_of_nonneg_left hs₃ hc, mul_le_mul_of_nonneg_left hs₄ hd, congrArg (· * Q.M) hs]

variable {Ω G : Type} [Fintype Ω] [AddCommGroup G] [Fintype G]
  (μ : Law Ω) (S T : Ω → G) {m : ℕ} (hm : 1 ≤ m) {u v r : ℝ} (hd : u^2 + v^2 < 1)

include hm hd in
theorem binary_limit (h : Bin μ S T (1/50000) m)
    (hr : LimitingRate (lift (profile μ S T) m u v) r) : r ≤ 1.702978620110 :=
  (LimitingRate.lift binary_weights.1 hm (binary_residue μ S T h)
    (binary_gaussian hd) hr).trans binary_weights.2.le

include hm hd in
theorem product_limit (h : ProdClass μ S T m)
    (hr : LimitingRate (lift (profile μ S T) m u v) r) : r ≤ 1.727607151844 :=
  (LimitingRate.lift product_weights.1 hm (product_residue μ S T h)
    (product_gaussian hd) hr).trans product_weights.2.le

include hm hd in
theorem excess_limit (h : Exc μ S T 2 m)
    (hr : LimitingRate (lift (profile μ S T) m u v) r) : r ≤ 1.734435464403 :=
  (LimitingRate.lift excess_weights.1 hm (excess_residue μ S T h)
    (excess_gaussian hd) hr).trans_eq excess_weights.2

/-- The final block limit needs no convergence of the profiles themselves. -/
lemma block_limit {C r : ℝ} {x : ℕ → ℝ} (h : Tendsto x atTop (𝓝 r))
    (hb : ∀ i, x i ≤ C) : r ≤ C :=
  le_of_tendsto h (Eventually.of_forall hb)

end C3c.Classes
