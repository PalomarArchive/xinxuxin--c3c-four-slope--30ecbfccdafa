module

public import C3c.Cond292.Precision

@[expose] public section

/-! The Gaussian profile in nats, with the common translation removed.
Only strict inequalities on this finite residue profile are needed. -/
noncomputable section
open Real Finset
namespace Cond292

def rows : Finset Row := {sRow,tRow,pRow,qRow,dRow}

def Cov.scale (C : Cov) (k : ℝ) : Cov := ⟨k*C.a,k*C.b,k*C.c⟩

def Cov.scalar (C : Cov) (l : Row) := (1/2:ℝ)*log (C.quad l)

def ideal (P : Profile) (L : ℕ) (C : Cov) : Profile :=
  ⟨P.s + L*C.scalar sRow, P.t + L*C.scalar tRow,
   P.p + L*C.scalar pRow, P.q + L*C.scalar qRow,
   P.d + L*C.scalar dRow, P.j + L*(1/2*log C.det)⟩

def shift (k : ℝ) := 1/2 * log (2*π*exp 1*k)

lemma Cov.scale_quad (C : Cov) (k : ℝ) (l : Row) :
    (C.scale k).quad l = k*C.quad l := by
  unfold scale quad
  ring

lemma Cov.scale_det (C : Cov) (k : ℝ) : (C.scale k).det = k^2*C.det := by
  unfold scale det
  ring

lemma Cov.scale_g (C : Cov) {k : ℝ} (hk : 0 < k) {l : Row} (hl : 0 < C.quad l) :
    (C.scale k).g l = C.scalar l + shift k := by
  rw [g, scale_quad, ← mul_assoc, log_mul (by positivity) hl.ne', scalar, shift]
  ring

lemma Cov.scale_gJ (C : Cov) {k : ℝ} (hk : 0 < k) (hd : 0 < C.det) :
    (C.scale k).gJ = 1/2 * log C.det + 2*shift k := by
  rw [gJ, scale_det, log_mul (pow_pos hk 2).ne' hd.ne', log_pow, shift,
    log_mul (by positivity) hk.ne']
  push_cast
  ring

lemma model_scale (a b r k : ℝ) :
    (model a b r).scale k = model (k*a) (k*b) r := by
  unfold Cov.scale model
  congr 1 <;> ring

lemma model_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (r : ℝ) (l : Row) (hl : l ∈ rows) :
    0 < (model a b r).quad l := by
  have he : (model a b r).quad l = a*((l.1:ℝ)+r*l.2)^2 + b*l.2^2 := by
    unfold model Cov.quad
    ring
  rw [he]
  simp only [rows, mem_insert, mem_singleton] at hl
  rcases hl with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [sRow,tRow,pRow,qRow,dRow] <;> positivity

lemma scale_width (C : Cov) (hd : 0 < C.det) {t e : ℝ} (ht : 0 < t) (he : 0 < e) :
    ∃ W : ℝ, ∀ K ≥ W, 0 < (1+e)*K^2 ∧
      ∀ l ∈ rows, (C.scale ((1+e)*K^2)).quad l / (C.scale ((1+e)*K^2)).det ≤ t := by
  let u l := |C.quad l| / (t*C.det)
  refine ⟨max 1 (∑ l ∈ rows, u l), fun K h => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h
  let k := (1+e)*K^2
  have hs : K ≤ k := by unfold k; nlinarith [mul_nonneg he.le (sq_nonneg K)]
  have hk : 0 < k := lt_of_lt_of_le (by linarith : 0 < K) hs
  refine ⟨hk,fun l hl => ?_⟩
  have hu := (single_le_sum (f := u) (fun _ _ => by unfold u; positivity) hl).trans (h₂.trans hs)
  have hv := (le_abs_self _).trans ((div_le_iff₀ (show 0 < t*C.det by positivity)).mp hu)
  rw [Cov.scale_quad, Cov.scale_det]
  change k * C.quad l / (k^2 * C.det) ≤ t
  field_simp
  linarith only [hv]

/-- An explicit tolerance for the open profile inequalities. -/
lemma rate_tolerance (P : Profile) (L : ℕ) (hL : 0 < L) {c : ℝ}
    (hd : P.M < P.d) (hj : P.j < 2*P.M) (hr : c < P.A) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/4 ∧ 6*L*t < P.d-P.M ∧
      9*L*t < (2-c)*P.d+(c-1)*P.j-c*P.M := by
  have hl : (0:ℝ) < L := by exact_mod_cast hL
  have h₀ := (lt_div_iff₀ (show 0 < P.M+P.d-P.j by linarith)).mp hr
  let u := (2-c)*P.d+(c-1)*P.j-c*P.M
  have hu : 0 < u := by unfold u; linarith
  let t := min (1/4:ℝ) (min ((P.d-P.M)/(12*L)) (u/(18*L)))
  have ht : 0 < t := by unfold t; have := sub_pos.mpr hd; positivity
  have h₁ : t ≤ (P.d-P.M)/(12*L) := le_trans (min_le_right ..) (min_le_left ..)
  have h₂ : t ≤ u/(18*L) := le_trans (min_le_right ..) (min_le_right ..)
  refine ⟨t,ht,min_le_left ..,?_,?_⟩
  · linarith [(le_div_iff₀ (by positivity : 0 < 12*(L:ℝ))).mp h₁]
  · change _ < u
    linarith [(le_div_iff₀ (by positivity : 0 < 18*(L:ℝ))).mp h₂]

lemma rate_transfer (P Q : Profile) (c v x : ℝ) (hc : 1 < c) (hc' : c < 2)
    (hx : 0 < x) (hd : 2*x < P.d-P.M)
    (hr : 3*x < (2-c)*P.d+(c-1)*P.j-c*P.M)
    (hm : Q.M ≤ P.M+v+x) (hz : P.d+v-x ≤ Q.d)
    (hj : P.j+2*v-x ≤ Q.j) (hQ : Q.j ≤ 2*Q.M) : Q.M < Q.d ∧ c < Q.A := by
  have h : Q.M < Q.d := by linarith
  refine ⟨h,(lt_div_iff₀ (show 0 < Q.M+Q.d-Q.j by linarith)).mpr ?_⟩
  linarith only [hr, mul_le_mul_of_nonneg_left hm (by linarith : 0 ≤ c),
    mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ 2-c),
    mul_le_mul_of_nonneg_left hj (by linarith : 0 ≤ c-1),
    mul_lt_mul_of_pos_right hc' hx]

end Cond292
