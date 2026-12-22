module

public import C3c.Cond292.Coverage

@[expose] public section

/-! C10 with the usual exponential type-class bounds as input.
All budgets are explicit. The matrix height and final edge count are rounded
here, so the type class does not depend on a favorable hash outcome. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Cond292.Hash

lemma tag_size (p : ℕ) [Fact p.Prime] (x d : ℝ) (hx : 0 ≤ x) (hd : log p ≤ d) :
    ∃ a : ℕ, exp x ≤ Fintype.card (Tag p a) ∧ (Fintype.card (Tag p a) : ℝ) ≤ exp (x+d) := by
  have hp : (1:ℝ) < p := by exact_mod_cast (Fact.out : Nat.Prime p).one_lt
  have hl := log_pos hp
  let a := ⌈x / log p⌉₊
  have h₁ : x ≤ (a:ℝ)*log p := (div_le_iff₀ hl).mp (Nat.le_ceil _)
  have h₂ : (a:ℝ)*log p ≤ x+d := by
    have h := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hx hl.le)) hl
    rw [add_mul, div_mul_cancel₀ _ hl.ne'] at h
    unfold a
    linarith
  have he : (Fintype.card (Tag p a) : ℝ) = exp ((a:ℝ)*log p) := by
    rw [exp_natCast_mul, exp_log (by linarith : (0:ℝ) < p)]
    simp [Tag, ZMod.card]
  exact ⟨a, he.symm ▸ exp_le_exp.mpr h₁, he.symm ▸ exp_le_exp.mpr h₂⟩

lemma round_size {x d : ℝ} (hx : 0 ≤ x) (hd : 2 ≤ exp d) :
    ∃ k : ℕ, 0 < k ∧ x ≤ log k ∧ log k ≤ x+d := by
  let k := ⌈exp x⌉₊
  have h₁ : exp x ≤ (k:ℝ) := Nat.le_ceil _
  have hk : 0 < (k:ℝ) := (exp_pos x).trans_le h₁
  refine ⟨k, by exact_mod_cast hk, (le_log_iff_exp_le hk).mpr h₁, (log_le_iff_le_exp hk).mpr ?_⟩
  rw [exp_add]
  have h₂ : (k:ℝ) < exp x + 1 := Nat.ceil_lt_add_one (exp_pos _).le
  nlinarith [one_le_exp_iff.mpr hx]

lemma size_product {k Q N : ℕ} {x y d : ℝ} (hk : 0 < k) (hk' : log k ≤ x)
    (hQ : (Q:ℝ) ≤ exp y) (hd : 2 ≤ exp d) (hN : exp (x + 2*y + d) ≤ N) :
    2*k*Q^2 ≤ N := by
  have hk'' := (log_le_iff_le_exp (show (0:ℝ) < k by exact_mod_cast hk)).mp hk'
  have he : 2*(k:ℝ)*(Q:ℝ)^2 ≤ N := by
    calc
      _ ≤ exp d * exp x * (exp y)^2 := by gcongr
      _ = exp (x + 2*y + d) := by rw [exp_add, exp_add, two_mul, exp_add]; ring
      _ ≤ _ := hN
  exact_mod_cast he

lemma count_budget {Q N : ℕ} {x y : ℝ} (hq : exp y ≤ Q) (hn : (N:ℝ) ≤ exp x) :
    (N:ℝ) * (Q:ℝ)⁻¹ ≤ exp (x-y) := by
  rw [← div_eq_mul_inv, exp_sub]
  gcongr

lemma log_budget {x d : ℝ} (hx : 0 ≤ x) (hd : 17 ≤ exp d) :
    log (16 * exp x + 1) ≤ x+d := by
  apply (log_le_iff_le_exp (by positivity)).mpr
  rw [exp_add]
  nlinarith [one_le_exp_iff.mpr hx]

/-- Choose a per-letter error small enough for both the requested rate and (9). -/
lemma choose_error (P : Profile) (L : ℕ) {c η : ℝ}
    (hp : 0 < P.M - P.k) (hc : 0 < c) (hr : c < P.A) (hl : 0 < L) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ 8*δ ≤ η*L ∧ 8*δ < P.M-P.k ∧
      c * (P.M-P.k+δ) ≤ P.j - 2*P.k - 7*δ := by
  have h₁ : 0 < P.j - 2*P.k - c*(P.M-P.k) := by
    unfold Profile.A Φ at hr
    unfold Profile.k at hp ⊢
    linarith [(lt_div_iff₀ (show 0 < P.M+P.d-P.j by linarith)).mp hr]
  let d := min (η*L/8) (min ((P.M-P.k)/16) ((P.j-2*P.k-c*(P.M-P.k))/(c+7)))
  have h₂ : 0 < d := by unfold d; positivity
  have h₃ : d ≤ η*L/8 := min_le_left ..
  have h₄ : d ≤ (P.M-P.k)/16 := le_trans (min_le_right ..) (min_le_left ..)
  have h₅ : d ≤ (P.j-2*P.k-c*(P.M-P.k))/(c+7) := le_trans (min_le_right ..) (min_le_right ..)
  exact ⟨d,h₂,by linarith,by linarith,by linarith [(le_div_iff₀ (by positivity : 0 < c+7)).mp h₅]⟩

variable {n p : ℕ} [Fact p.Prime] {I : Type} [Fintype I] (S T : I → Vec n)

/-- From untrimmed type bounds to a single common hash satisfying both conclusions. -/
theorem amplify (P : Profile) (L : ℕ) (b η c δ : ℝ) (t : Fin 4)
    (hj : Function.Injective (fun i => (S i, T i)))
    (hsep : ∀ r, separates p (univ.image (tests S T r)))
    (hd : P.M < P.d) (hk : 0 ≤ P.k) (hc : 0 < c)
    (hδ : 0 < δ) (hη : 8*δ ≤ η*L) (hm : 8*δ < P.M-P.k)
    (hr : c*(P.M-P.k+δ) ≤ P.j-2*P.k-7*δ)
    (hb : 0 < b) (hlarge₀ : 17 ≤ exp (b*(δ/2))) (hp : log p ≤ b*δ)
    (hs : exp (b*(P.j-δ)) ≤ Fintype.card I)
    (hD : ∀ i, ((fiber (S - 2 • T) i).card:ℝ) ≤ exp (b*(P.k+δ/2)))
    (hU : ∀ i, ((fiber (tests S T t) i).card:ℝ) ≤ exp (b*(P.j-P.M+δ)))
    (hV : ∀ r, ((univ.image (tests S T r)).card:ℝ) ≤ exp (b*(P.M+δ))) :
    ∃ (a : ℕ) (h : Matrix p n a) (y : Tag p a × Tag p a) (s : Finset I) (h₀ : 0 < s.card),
      let Q := child S T s h₀
      (∀ i ∈ s, tags S T h i = y) ∧ Set.InjOn (S - 2 • T) s ∧
      P.transfer Q L b η ∧ 0 < c*Q.M ∧ c*Q.M ≤ Q.d := by
  have hlarge : 17 ≤ exp (b*δ) := hlarge₀.trans (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (by linarith) hb.le))
  have h₀ : P.k = P.j - P.d := rfl
  have hA : 0 < P.M-P.k := by linarith
  have hB : 0 ≤ P.j-2*P.k-7*δ := by linarith [mul_pos hc (add_pos hA hδ)]
  obtain ⟨a, hq, hq'⟩ := tag_size p (b*(P.k+δ)) (b*δ) (by positivity) hp
  obtain ⟨k, hkp, hk₁, hk₂⟩ := round_size (mul_nonneg hb.le hB) (show 2 ≤ exp (b*δ) by linarith)
  let K := 16*exp (b*(P.j-P.M-P.k))
  let V := 16*exp (b*(P.M-P.k))
  have hK : log (K+1) ≤ b*(P.j-P.M-P.k) + b*δ :=
    log_budget (mul_nonneg hb.le (by linarith)) hlarge
  have hV' : log (V+1) ≤ b*(P.M-P.k) + b*δ := log_budget (by positivity) hlarge
  have hpos : 0 < log k - log (K+1) := by
    linarith only [hk₁,hK,mul_lt_mul_of_pos_left hm hb]
  refine ⟨a, ?_⟩
  exact simultaneous (a := a) S T P L b η c t k K V hj hsep
    (by unfold K; positivity) (by unfold V; positivity) hkp
    (size_product hkp hk₂ hq' (by linarith : 2 ≤ exp (b*δ)) (by
      convert hs using 2
      ring))
    (fun i => (count_budget hq (hD i)).trans (by
      rw [show b*(P.k+δ/2)-b*(P.k+δ) = -(b*(δ/2)) by ring, exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)))
    (fun i => (count_budget hq (hU i)).trans (by
      rw [show b*(P.j-P.M+δ)-b*(P.k+δ) = b*(P.j-P.M-P.k) by ring]; unfold K; linarith))
    (fun r => (count_budget hq (hV r)).trans (by
      rw [show b*(P.M+δ)-b*(P.k+δ) = b*(P.M-P.k) by ring]; unfold V; linarith))
    (by linarith only [hk₂, mul_le_mul_of_nonneg_left hη hb.le, mul_pos hb hδ])
    (by linarith only [hk₁, hK, mul_le_mul_of_nonneg_left hη hb.le])
    hpos hc (by linarith only [hk₁, mul_le_mul_of_nonneg_left hr hb.le,
      mul_le_mul_of_nonneg_left hV' hc.le])

end Cond292.Hash
