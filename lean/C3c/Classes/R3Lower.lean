module

public import C3c.Classes.R3Profile

/-! The systematic projection and iid word law used in the Lean proof
of Theorem 1.1. Restore the redundant parity bits and let the decoding
error tend to zero instead of stopping at a fixed tolerance. -/
@[expose] public section
noncomputable section
namespace C3c.Classes.R3
open C3c.Lower Mixed Proj Amp Filter
open scoped Classical Topology

variable {d m l n : ℕ}

/-- Keep the raw order-four and order-five rows of Lower.Proj. -/
def full (M : Mat d m l) : Vec (d+m) →+ Group (d+m) m l where
  toFun v := (Proj.parity v, fun i => (pivot M.1 v i : ZMod 4),
    fun i => (dot (M.2 i) v : ZMod 5))
  map_zero' := by
    ext i <;> simp [Proj.parity,pivot,front,back,dot]
  map_add' v w := by
    have hr (i : Idx d m l 0) : raw M (v+w) i = raw M v i + raw M w i := by
      simpa only [one_mul] using! raw_linear M v w 1 1 i
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · exact Int.cast_add _ _
    · exact (congrArg (fun z : ℤ => (z : ZMod 4)) (hr (.inr (.inl i)))).trans
        (Int.cast_add _ _)
    · exact (congrArg (fun z : ℤ => (z : ZMod 5)) (hr (.inr (.inr (.inl i))))).trans
        (Int.cast_add _ _)

theorem full_eq (M : Mat d m l) (r : ℕ) (v w : Vec (d+m)) :
    full M v = full M w ↔ project r M v = project r M w := by
  constructor
  · intro h
    obtain ⟨h₂,h₄,h₅⟩ := (Prod.mk.inj h).imp_right Prod.mk.inj
    funext i
    rcases i with i|i|i|i
    · exact (ZMod.intCast_eq_intCast_iff' _ _ 2).mp (congrFun h₂ (i.castAdd m))
    · exact (ZMod.intCast_eq_intCast_iff' _ _ 4).mp (congrFun h₄ i)
    · exact (ZMod.intCast_eq_intCast_iff' _ _ 5).mp (congrFun h₅ i)
    · rfl
  · intro h
    refine Prod.ext (recover_parity M h) (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · exact (ZMod.intCast_eq_intCast_iff' _ _ 4).mpr (congrFun h (.inr (.inl i)))
    · exact (ZMod.intCast_eq_intCast_iff' _ _ 5).mpr (congrFun h (.inr (.inr (.inl i))))

/-- Reindex the rows when the equalities determining their sizes are
propositional. The first component and word law do not change. -/
def reindex (hm : m = rows₄ n) (hl : l = rows₅ n)
    (π : Vec n →+ Group n m l) (h : ∀ v, (π v).1 = Proj.parity v) : Data n where
  μ := words n
  π := {
    toFun := fun v => ((π v).1, fun i => (π v).2.1 (i.cast hm.symm),
      fun i => (π v).2.2 (i.cast hl.symm))
    map_zero' := by simp; exact ⟨rfl,rfl⟩
    map_add' := by intros; simp; exact ⟨rfl,rfl⟩ }
  binary := h

theorem reindex_eq (hm : m = rows₄ n) (hl : l = rows₅ n)
    (π : Vec n →+ Group n m l) (h : ∀ v, (π v).1 = Proj.parity v) (v w : Vec n) :
    (reindex hm hl π h).π v = (reindex hm hl π h).π w ↔ π v = π w := by
  subst m l
  rfl

def fromLower (M : Mat d m l) (hm : m = rows₄ (d+m)) (hl : l = rows₅ (d+m)) :=
  reindex hm hl (full M) (fun _ => rfl)

/-- A paper-group presentation of the actual Lower residue pair. -/
inductive Systematic : {n : ℕ} → Data n → Prop
  | ofMat {d m l : ℕ} (M : Mat d m l) (hm : m = rows₄ (d+m)) (hl : l = rows₅ (d+m)) :
      Systematic (fromLower M hm hl)

/-- Target and joint entropy agree before and after restoring the parity
coordinates, for any number of trivial padding rows in Lower. -/
theorem lower_entropies (M : Mat d m l) (hm : m = rows₄ (d+m)) (hl : l = rows₅ (d+m))
    (r : ℕ) :
    let B := fromLower M hm hl
    B.P.D = H (words (d+m)) (output r M) ∧
    B.P.J = H (words (d+m)) (inputs r M) := by
  intro B
  have he (v w) : B.π v = B.π w ↔ project r M v = project r M w :=
    (reindex_eq hm hl (full M) (fun _ => rfl) v w).trans (full_eq M r v w)
  rw [← entropy_bridge _ (output r M), ← entropy_bridge _ (inputs r M)]
  change (onSupport B.μ).H (fun p => B.R p - 2 • B.Q p) = _ ∧
    (onSupport B.μ).H (fun p => (B.R p, B.Q p)) = _
  constructor
  · apply (onSupport B.μ).equiv
    intro i j
    simp only [Data.R,Data.Q,← map_nsmul,← map_sub]
    exact he (read delta i.val) (read delta j.val)
  · apply (onSupport B.μ).equiv
    intro i j
    simp only [Data.R,Data.Q,inputs,Prod.mk.injEq,he]

/-- Free tolerance for the two collision estimates. Lower.ratio_bounds
specializes it to a fixed positive number. Here we retain a vanishing one. -/
theorem ratios {t ε ρ : ℝ} (ht : 1 ≤ t) (hρ : 8 ≤ ρ*t)
    (he : (n:ℝ)*ε = t^2/8)
    (hm : (n:ℝ)*e₀/2 + t^2 ≤ m)
    (hl : (n:ℝ)*e₀/2 + t^2 ≤ l*log₂ 5) :
    Real.exp (n*((I+G)*Real.log 2+2*ε)) * (1/(5:ℝ)^l) ≤ ρ/2 ∧
    Real.exp (n*(e₀*Real.log 2+ε)) * (1/(2:ℝ)^m * (1/(5:ℝ)^l)) ≤ ρ/2 := by
  have gap (a b : ℝ) (h : a+t^2/4 ≤ b) : Real.exp a * (1/Real.exp b) ≤ ρ/2 := by
    rw [← div_eq_mul_one_div, ← Real.exp_sub]
    refine le_trans (Real.exp_le_exp.mpr (by linarith : a-b ≤ -(t^2/4))) ?_
    rw [Real.exp_neg,← one_div,div_le_iff₀ (Real.exp_pos _)]
    have hp : 0 ≤ ρ := nonneg_of_mul_nonneg_left (by linarith : 0 ≤ ρ*t) (by linarith)
    have hb : t/4 ≤ Real.exp (t^2/4) := by nlinarith [Real.add_one_le_exp (t^2/4)]
    linarith only [hρ,mul_le_mul_of_nonneg_left hb hp]
  have h₂ : 1/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hp : 0 < Real.log 2 := by linarith
  unfold log₂ at hl
  rw [← mul_div_assoc,le_div_iff₀ hp] at hl
  have h₃ := mul_le_mul_of_nonneg_right hm hp.le
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg t)
  have h₅ := mul_le_mul_of_nonneg_right correction_budget.le
    (by positivity : 0 ≤ (n:ℝ)*Real.log 2)
  have e₅ : (5:ℝ)^l = Real.exp (l*Real.log 5) := by
    rw [Real.exp_natCast_mul,Real.exp_log (by norm_num)]
  have e₂ : (2:ℝ)^m = Real.exp (m*Real.log 2) := by
    rw [Real.exp_natCast_mul,Real.exp_log (by norm_num)]
  rw [e₅,e₂,one_div_mul_one_div,← Real.exp_add]
  constructor <;> apply gap <;> linarith [sq_nonneg t]

def root (n : ℕ) := (n:ℝ)^((1:ℝ)/3)
def tolerance (n : ℕ) := (64 * |variance| + 8) / root n
def penalty (n : ℕ) := 1 + 4 * tolerance n * (4 * n)

/-- Use Lower's finite averaging over the systematic matrices at the
prescribed dimensions. Here ε = 1/(8t), ρ = O(1/t), n = t³. -/
theorem choose_systematic (ht : 1 ≤ root n) (hr : rows₄ n ≤ n) :
    ∃ B : Data n, Systematic B ∧ Source B.μ ∧
      n * (1 + e₀) - penalty n ≤ B.P.D ∧ n * (1 + U₀) - penalty n ≤ B.P.J := by
  have hc : (root n)^3 = (n:ℝ) := by
    unfold root
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have ho : overhead n = (root n)^2 := by
    unfold root overhead
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have hp : 0 < root n := by linarith
  have hρ : tolerance n * root n = 64 * |variance| + 8 :=
    div_mul_cancel₀ _ hp.ne'
  let ε := 1 / (8 * root n)
  have he : (n:ℝ)*ε = (root n)^2/8 := by
    unfold ε
    rw [← hc]
    field_simp
  have hv : variance ≤ tolerance n * n * ε^2 := by
    have he' : tolerance n * (n:ℝ) * ε^2 = tolerance n * root n / 64 := by
      unfold ε
      rw [← hc]
      field_simp
      ring
    rw [he',hρ]
    linarith [le_abs_self variance]
  have hf : 0 < log₂ 5 := lt_of_lt_of_le (by norm_num) log5.1
  have hm : (n:ℝ)*e₀/2 + (root n)^2 ≤ rows₄ n := by rw [← ho]; exact Nat.le_ceil _
  have hl : (n:ℝ)*e₀/2 + (root n)^2 ≤ rows₅ n * log₂ 5 := by
    rw [← ho]
    exact (div_le_iff₀ hf).mp (Nat.le_ceil _)
  obtain ⟨h₁,h₂⟩ := ratios ht (by linarith [abs_nonneg variance] : 8 ≤ tolerance n * root n)
    he hm hl
  have hn : 0 < n := by exact_mod_cast (show (0:ℝ) < n by rw [← hc]; positivity)
  have hpos : 0 ≤ tolerance n := by unfold tolerance; positivity
  generalize em : rows₄ n = m at *
  generalize el : rows₅ n = l at *
  obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le' hr
  subst n
  obtain ⟨M,hD,hJ⟩ := select_matrices (r := 0) (show 0 < ε by unfold ε; positivity)
    hpos hn hv h₁ h₂
  refine ⟨fromLower M em.symm el.symm, .ofMat _ _ _, words_source _, ?_⟩
  obtain ⟨hd,hj⟩ := lower_entropies M em.symm el.symm 0
  rw [hd,hj]
  unfold penalty
  constructor <;> linarith only [hD,hJ]

theorem root_limit : Tendsto (fun k => root (N k)) atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp size_limit

theorem penalty_limit : Tendsto (fun k => penalty (N k) / N k) atTop (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := 64 * |variance| + 8)).div_atTop root_limit
  have hc := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop size_limit).add (ht.const_mul 16)
  rw [mul_zero, add_zero] at hc
  refine hc.congr' ?_
  filter_upwards [size_limit.eventually (eventually_gt_atTop 0)] with k hk
  unfold penalty tolerance
  field_simp
  ring

theorem rows_fit : ∀ᶠ k in atTop, rows₄ (N k) ≤ N k := by
  filter_upwards [cost_limit.eventually (Iio_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    size_limit.eventually (eventually_gt_atTop 0)] with k hk hn
  have he := (div_lt_iff₀ hn).mp hk
  have hl := mul_nonneg (Nat.cast_nonneg (α := ℝ) (rows₅ (N k)))
    (show 0 ≤ log₂ 5 from le_trans (by norm_num) log5.1)
  have hb := mul_le_mul_of_nonneg_left bounds_e₀.2 hn.le
  exact_mod_cast (show (rows₄ (N k):ℝ) ≤ N k by linarith only [rows_cost (N k),hl,hb,he,hn])

/-- Fill in the irrelevant initial segment with the parity projection. -/
theorem systematic_family :
    ∃ B : ∀ k, Data (N k), ∀ᶠ k in atTop, Systematic (B k) ∧ Source (B k).μ ∧
      N k * (1 + e₀) - penalty (N k) ≤ (B k).P.D ∧
      N k * (1 + U₀) - penalty (N k) ≤ (B k).P.J := by
  let initial (n : ℕ) : Data n :=
    ⟨words n, ⟨⟨fun v => (Proj.parity v,0), by simp; funext i; simp [Proj.parity]⟩, by
      intro v w
      ext i <;> simp [Proj.parity]⟩,fun _ => rfl⟩
  let ok := fun k => 1 ≤ root (N k) ∧ rows₄ (N k) ≤ N k
  let B := fun k => if h : ok k then (choose_systematic h.1 h.2).choose else initial (N k)
  refine ⟨B,?_⟩
  filter_upwards [root_limit.eventually (eventually_ge_atTop 1),rows_fit] with k ht hr
  simp only [B, dite_eq_left (show ok k from ⟨ht,hr⟩)]
  exact (choose_systematic ht hr).choose_spec

end C3c.Classes.R3
