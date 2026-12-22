module

public import C3c.Classes.R3Membership

/-! Profile estimates at the actual rounded dimensions. -/
@[expose] public section
noncomputable section
namespace C3c.Classes.R3
open C3c.Lower Mixed Proj Amp Finset Filter
open scoped Classical Topology

variable {n : ℕ} (B : Data n)

/-- Given w, the order-four component of the sum is known modulo two.
Encode its remaining bit by halving the input difference before projection. -/
theorem Data.plus_le (h : Source B.μ) :
    B.P.plus ≤ n * Hw + (rows₄ n + rows₅ n * log₂ 5) := by
  let z := fun p : Word n => fun i => (sumDigit (p i) - wa (p i)) / 2
  let tag := fun p : Word n =>
    ((fun i => (((B.π (z p)).2.1 i).val : ZMod 2)), (B.π (read sumDigit p)).2.2)
  have eq (p) (hp : p ∈ B.μ.support) :
      B.π (read sumDigit p) = B.π (read wa p) + (B.π (z p) + B.π (z p)) := by
    rw [← map_add, ← map_add]
    apply congrArg B.π
    funext i
    have e := (sample_checks _ (h.valid _ hp i)).2.2.2.2.2
    simp only [Pi.add_apply,Amp.read,z,sumDigit]
    omega
  have obs : B.R + B.Q = fun p => B.π (read sumDigit p.val) := by
    funext p
    rw [Pi.add_apply,Data.R,Data.Q,← map_add]
    rfl
  change (onSupport B.μ).H (B.R + B.Q) ≤ _
  rw [obs,entropy_bridge B.μ (fun p => B.π (read sumDigit p))]
  refine (B.μ.H_mono (f := fun p => (read wa p,tag p)) ?_).trans
    ((B.μ.H_pair_le _ _).trans (add_le_add (by simpa only [H_wa] using h.read_le wa)
      (H_extra _ _)))
  intro p hp q hq e
  obtain ⟨ew,et⟩ := Prod.mk.inj e
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.mk.inj et).2)
  · rw [eq p hp,eq q hq,ew]
    funext i
    simp only [Prod.fst_add,Pi.add_apply]
    have two : ∀ a : ZMod 2, a + a = 0 := by decide
    rw [two,two]
  · rw [eq p hp,eq q hq,ew]
    funext i
    simp only [Prod.snd_add,Prod.fst_add,Pi.add_apply]
    have two : ∀ a b : ZMod 4, (a.val : ZMod 2) = b.val → a+a = b+b := by decide
    exact congrArg (_ + ·) (two _ _ (congrFun (Prod.mk.inj et).1 i))

theorem Data.minus_le (h : Source B.μ) : B.P.minus ≤ n * Mixed.Q := by
  let f := fun a => da a - db a
  have obs : B.R - B.Q = fun p => B.π (read f p.val) := by
    funext p
    rw [Pi.sub_apply,Data.R,Data.Q,← map_sub]
    rfl
  change (onSupport B.μ).H (B.R - B.Q) ≤ _
  rw [obs,entropy_bridge B.μ (fun p => B.π (read f p))]
  exact (B.μ.H_mono (fun _ _ _ _ e => congrArg B.π e)).trans
    ((h.read_le f).trans (mul_le_mul_of_nonneg_left H_difference (by positivity)))

theorem Data.gap {m : ℕ} (hm : 0 < m) :
    (B.lifted m).J < 2 * (B.lifted m).M := by
  have sub : B.P.J ≤ B.P.s + B.P.t := (onSupport B.μ).subadd B.R B.Q
  have hg : (gaussian u x).J < (gaussian u x).s + (gaussian u x).t := by
    have hh := Real.log_lt_log (by norm_num [u,x] : 0 < 1-u^2-x^2)
      (by norm_num [u,x] : 1-u^2-x^2 < (1+u)*(1-u))
    rw [Real.log_mul (by norm_num [u]) (by norm_num [u])] at hh
    simp only [gaussian,log₂]
    linarith only [div_lt_div_of_pos_right hh (Real.log_pos (by norm_num : (1:ℝ)<2)),
      add_div (Real.log (1+u)) (Real.log (1-u)) (Real.log 2)]
  let P := B.lifted m
  have hs : P.s ≤ P.M := le_max_of_le_left (le_max_left _ _)
  have ht : P.t ≤ P.M := le_max_of_le_left (le_max_right _ _)
  have he : P.J < P.s + P.t := by
    simp only [P,Data.lifted,lift]
    linarith only [sub,mul_lt_mul_of_pos_left hg (by positivity : (0:ℝ) < m)]
  change P.J < 2 * P.M
  linarith only [hs,ht,he]

def cost (n : ℕ) := 2 * overhead n + 4

theorem rows_cost (n : ℕ) :
    (rows₄ n:ℝ) + rows₅ n * log₂ 5 ≤ n * e₀ + cost n := by
  let z := (n:ℝ)*e₀/2 + overhead n
  have hz : 0 ≤ z := by
    have : 0 ≤ e₀ := by linarith [bounds_e₀]
    unfold z overhead
    positivity
  have h5 : 0 < log₂ 5 := by
    change 0 < C3c.log₂ 5
    linarith [log5]
  have h₄ : (rows₄ n:ℝ) < z + 1 := Nat.ceil_lt_add_one hz
  have h₅ : (rows₅ n:ℝ) * log₂ 5 < z + log₂ 5 := by
    have he := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hz h5.le)) h5
    rwa [add_mul, div_mul_cancel₀ _ h5.ne', one_mul] at he
  unfold z at h₄ h₅
  unfold cost
  linarith only [h₄,h₅,show log₂ 5 ≤ 3 from log5.2]

theorem Data.max_le {k : ℕ} (A : Data (N k)) (h : Source A.μ) :
    (A.lifted (L k)).M ≤ N k * Mixed.mixed.M + cost (N k) := by
  have hp : 0 ≤ cost (N k) := by unfold cost overhead; positivity
  have ha := A.axes h
  have hb := A.plus_le h
  have hc := A.minus_le h
  have hd := rows_cost (N k)
  have hf (F : Noise.Test) :=
    mul_le_mul_of_nonneg_left (base_bound F) (Nat.cast_nonneg (α := ℝ) (N k))
  simp only [Profile.M,Data.lifted,lift,gaussian,length_eq,max_le_iff,log₂]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · have hs := hf .s
    simp only [base,Noise.Test.σ,C3c.log₂] at hs
    linarith only [hs,ha.1,hp]
  · have ht := hf .t
    simp only [base,Noise.Test.σ,C3c.log₂] at ht
    linarith only [ht,ha.2,hp]
  · have hs := hf .plus
    simp only [base,Noise.Test.σ,C3c.log₂] at hs
    linarith only [hs,hb,hd]
  · have ht := hf .minus
    simp only [base,Noise.Test.σ,C3c.log₂] at ht
    linarith only [ht,hc,hp]

theorem size_limit : Tendsto (fun k => (N k:ℝ)) atTop atTop := by
  simpa only [N,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ)<10^18)

theorem cost_limit : Tendsto (fun k => cost (N k) / N k) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/3)).comp size_limit
  have hc := (h.const_mul 2).add
    ((tendsto_const_nhds (x := (4:ℝ))).div_atTop size_limit)
  rw [mul_zero,add_zero] at hc
  refine hc.congr' ?_
  filter_upwards [size_limit.eventually (eventually_gt_atTop 0)] with k hk
  simp only [Function.comp_apply, cost, overhead, add_div, mul_div_assoc,
    show -(1/3:ℝ) = 2/3 - 1 by norm_num, Real.rpow_sub_one hk.ne']

def loss (a : ℝ) (n : ℕ) := a * log₂ (Real.exp 1 * Real.sqrt n) + 1

theorem loss_limit (a : ℝ) :
    Tendsto (fun k => loss a (N k) / N k) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp size_limit
  have hc := (tendsto_const_nhds (x := (1:ℝ))).div_atTop size_limit
  have hm := (((hc.add (h.div_const 2)).div_const (Real.log 2)).const_mul a).add hc
  simp only [zero_div, add_zero, mul_zero] at hm
  refine hm.congr' ?_
  filter_upwards [size_limit.eventually (eventually_gt_atTop 0)] with k hk
  simp only [loss,log₂,Function.comp_apply,id_eq,Real.log_mul (Real.exp_pos _).ne'
    (Real.sqrt_pos.mpr hk).ne',Real.log_exp,Real.log_sqrt hk.le]
  ring

/-- One-sided errors suffice for the lower limit. -/
theorem Data.bounds {k : ℕ} (A : Data (N k)) (h : Source A.μ) {a b : ℝ}
    (hd : N k * (1 + e₀) - a ≤ A.P.D) (hj : N k * (1 + U₀) - b ≤ A.P.J)
    (hk : 0 < k) :
    let P := A.lifted (L k)
    let n := (N k : ℝ)
    P.M ≤ n * (Mixed.mixed.M + cost (N k)/n) + 0 ∧
    n * (Mixed.mixed.D - a/n) + 0 ≤ P.D ∧
    n * (Mixed.mixed.J - b/n) + 2*0 ≤ P.J := by
  have hn : (0:ℝ) < N k := by unfold N; positivity
  simp only [add_zero,mul_zero,mul_add,mul_sub,mul_div_cancel₀ _ hn.ne']
  refine ⟨A.max_le h,?_,?_⟩
  · simp only [Data.lifted,lift,gaussian,log₂,length_eq,Mixed.mixed,C3c.log₂]
    linarith only [hd]
  · simp only [Data.lifted,lift,gaussian,log₂,length_eq,Mixed.mixed,C3c.log₂]
    linarith only [hj]

theorem transfer (B : ∀ k, Data (N k)) (a b : ℕ → ℝ)
    (ha : Tendsto (fun k => a k / N k) atTop (𝓝 0))
    (hb : Tendsto (fun k => b k / N k) atTop (𝓝 0))
    (h : ∀ᶠ k in atTop, Source (B k).μ ∧
      N k * (1 + e₀) - a k ≤ (B k).P.D ∧ N k * (1 + U₀) - b k ≤ (B k).P.J) :
    (∀ᶠ k in atTop, (B k).Conditions (L k) ∧
      let P := (B k).lifted (L k)
      2 * P.M > P.J ∧ P.D > P.M) ∧
    liminf (fun k => ((B k).lifted (L k)).rate) atTop ≥ star ∧ star > c₁ := by
  let P := fun k => (B k).lifted (L k)
  obtain ⟨hd,hj,hs,ht⟩ := certificate
  have h₀ : 1 < star := lt_trans (by norm_num [c₁] : 1 < c₁) hs
  have h₂ : star < 2 := lt_trans ht (by norm_num)
  have hr (z : ℝ) (hz : 1 < z) (hz' : z < star) :
      ∀ᶠ k in atTop, (P k).M < (P k).D ∧ z < (P k).rate := by
    have hm := (phi_gt (by linarith only [hd,hj] :
      0 < Mixed.mixed.M + Mixed.mixed.D - Mixed.mixed.J)).mp hz'
    have he := Tendsto.eventually_lt
      (((tendsto_const_nhds (x := Mixed.mixed.M)).add cost_limit).const_mul z)
      ((((tendsto_const_nhds (x := Mixed.mixed.D)).sub ha).const_mul (2-z)).add
       (((tendsto_const_nhds (x := Mixed.mixed.J)).sub hb).const_mul (z-1)))
      (by simpa only [add_zero,sub_zero] using hm)
    filter_upwards [he,h,eventually_gt_atTop 0] with k hk hB hk'
    obtain ⟨hm',hd',hj'⟩ := (B k).bounds hB.1 hB.2.1 hB.2.2 hk'
    exact margin_transfer hz (hz'.trans h₂) (by unfold N; positivity : (0:ℝ)<N k)
      hk hm' hd' hj' ((B k).gap (by unfold L; positivity : 0 < L k)).le
  obtain ⟨z,hz,hz'⟩ := exists_between h₀
  have he := hr z hz hz'
  refine ⟨?_,?_,hs⟩
  · filter_upwards [he,h,eventually_gt_atTop 0] with k hk hB hk'
    exact ⟨(B k).conditions hB.1 hk', (B k).gap (by unfold L; positivity), hk.1⟩
  · have hu : ∀ᶠ k in atTop, (P k).rate ≤ 2 := by
      filter_upwards [he,eventually_gt_atTop 0] with k hk hk'
      have hg : (P k).J < 2 * (P k).M := (B k).gap (by unfold L; positivity)
      exact (div_le_iff₀ (by linarith only [hk.1,hg] :
        0 < (P k).M + (P k).D - (P k).J)).mpr (by linarith only [hg])
    apply le_of_forall_lt_imp_le_of_dense
    intro y hy
    apply le_liminf_of_le (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge
    filter_upwards [hr (max z y) (lt_max_of_lt_left hz) (max_lt hz' hy)] with k hk
    exact (le_max_right _ _).trans hk.2.le

end C3c.Classes.R3
