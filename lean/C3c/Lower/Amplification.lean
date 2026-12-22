module

public import C3c.Lower.Graphs
public import C3c.Lower.Phi
public import Mathlib.NumberTheory.Bertrand

@[expose] public section
/-! Quantitative overheads for amplification. We allow a small positive
slack per coordinate and absorb all finite factors by increasing n. -/
noncomputable section
namespace C3c.Lower.Amp
open Noise Finset Filter Real

theorem choose_prime {r : ℝ} (hr : 1 ≤ r) :
    ∃ p : ℕ, Nat.Prime p ∧ 4*r < p ∧ (p:ℝ) ≤ 10*r := by
  have hn : 0 < ⌈4*r⌉₊ := Nat.ceil_pos.mpr (by linarith)
  obtain ⟨p,h₃,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul _ hn.ne'
  have h₁' : (⌈4*r⌉₊:ℝ) < p := by exact_mod_cast h₁
  have h₂' : (p:ℝ) ≤ 2*⌈4*r⌉₊ := by exact_mod_cast h₂
  exact ⟨p,h₃,lt_of_le_of_lt (Nat.le_ceil _) h₁',
    by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ 4*r)]⟩

theorem graph_bounds {n p : ℕ} [Fact p.Prime] (μ : Law Letter) (hp : width μ < p)
    (s : Finset (Block n)) (hs : s ⊆ (μ.iid (Fin n)).support)
    {u v w : ℝ} (h₁ : exp u/2 ≤ (s.card:ℝ))
    (h₂ : ∀ F : Test, ((s.image (read F.apply)).card:ℝ) ≤ exp v)
    (h₃ : ∀ d, ((s.filter fun i => read D i = d).card:ℝ) ≤ exp w)
    (h₄ : w ≤ v) (h₅ : 4*exp w < p) (h₆ : (p:ℝ) ≤ 10*exp w) :
    ∃ (A B : Finset ℤ) (T : Finset Letter), T ⊆ A ×ˢ B ∧ Set.InjOn diff ↑T ∧
      exp (u-2*w) ≤ 400*(T.image diff).card ∧ (size A B T:ℝ) ≤ 32*exp (v-w) := by
  obtain ⟨G,_,hi,hg,ht⟩ := restrict_block μ hp s hs (exp_pos v).le h₂
    (fun d => (h₃ d).trans (by linarith))
  obtain ⟨A,B,T,hs',hi',ht',hm⟩ := realize G hi ht
  refine ⟨A,B,T,hs',hi',?_,hm.trans ?_⟩
  · rw [ht',exp_sub,div_le_iff₀ (exp_pos _),two_mul,exp_add]
    have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg p) h₆ 2)
      (Nat.cast_nonneg (α := ℝ) G.card)
    linarith
  · rw [exp_sub]
    have h₇ : exp w ≤ p := by linarith [exp_pos w]
    have h₈ := div_le_div_of_nonneg_left (exp_pos v).le (exp_pos w) h₇
    have h₉ := (one_le_div (exp_pos w)).mpr (exp_le_exp.mpr h₄)
    linarith

theorem graph_conclusion {u v c : ℝ} {A B : Finset ℤ} {T : Finset Letter}
    (hs : T ⊆ A ×ˢ B) (hu : Real.exp u ≤ 400*(T.image diff).card)
    (hv : (size A B T : ℝ) ≤ 32*Real.exp v)
    {m : ℕ} (hc : 0 ≤ c) (hm : 400*(m:ℝ)^2 ≤ Real.exp u)
    (h : 400*(32:ℝ)^c ≤ Real.exp (u - v*c)) :
    m ≤ size A B T ∧ (size A B T:ℝ)^c ≤ (T.image diff).card := by
  constructor
  · have ht : ((T.image diff).card:ℝ) ≤ (size A B T:ℝ)^2 := by
      have h₁ : A.card ≤ size A B T := le_max_of_le_left (le_max_left _ _)
      have h₂ : B.card ≤ size A B T := le_max_of_le_left (le_max_right _ _)
      have h₃ := (card_image_le (s := T) (f := diff)).trans (card_le_card hs)
      rw [card_product] at h₃
      rw [sq]
      exact_mod_cast h₃.trans (Nat.mul_le_mul h₁ h₂)
    have he : (m:ℝ) ≤ size A B T := by nlinarith [Nat.cast_nonneg (α := ℝ) (size A B T)]
    exact_mod_cast he
  · have h' := Real.rpow_le_rpow (by positivity) hv hc
    rw [Real.mul_rpow (by norm_num) (Real.exp_pos _).le, ← Real.exp_mul] at h'
    rw [Real.exp_sub,le_div_iff₀ (Real.exp_pos _)] at h
    linarith

theorem enough_length {a b d ε : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (he : 0 < ε) (W V X Y : ℝ) :
    ∃ n : ℕ, 0 < n ∧ V ≤ n*ε^2 ∧ W ≤ exp (n*a) ∧ X ≤ exp (n*b) ∧ Y ≤ exp (n*d) := by
  have h (x : ℝ) (hx : 0 < x) : Tendsto (fun n : ℕ => exp (n*x)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hx)
  have h' : Tendsto (fun n : ℕ => (n:ℝ)*ε^2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity)
  exact ((eventually_gt_atTop (0:ℕ)).and ((h'.eventually (eventually_ge_atTop V)).and
    (((h a ha).eventually (eventually_ge_atTop W)).and
      (((h b hb).eventually (eventually_ge_atTop X)).and
        ((h d hd).eventually (eventually_ge_atTop Y)))))).exists

/-- L-Amp. The strict slack in the exponent allows weak typical sets
instead of exact rational types. J and hD are taken before hashing. -/
theorem amplify (μ : Law Letter) {M c : ℝ} (hc : 0 ≤ c)
    (ht : ∀ F : Test, H μ F.apply ≤ M)
    (hD : M < H μ D) (hr : c < Φ M (H μ D) (entropy μ)) : SetBound c := by
  let J := entropy μ
  let k := J - H μ D
  have hj : J ≤ 2*M := by
    have h := μ.H_pair_le Test.s.apply Test.t.apply
    have he : (fun p => (Test.s.apply p,Test.t.apply p)) = (id : Letter → Letter) := rfl
    rw [he, Law.H_id] at h
    exact h.trans (by linarith [ht .s,ht .t])
  have hk : 0 ≤ k := by
    have h : H μ D ≤ H μ id := μ.H_mono fun _ _ _ _ e => congrArg D e
    rw [Law.H_id] at h
    exact sub_nonneg.mpr h
  have hd : 0 < M+H μ D-J := by linarith
  change c < (2*H μ D-J)/(M+H μ D-J) at hr
  rw [lt_div_iff₀ hd] at hr
  have hl := Real.log_pos (by norm_num : (1:ℝ) < 2)
  let A := (J-2*k)*log 2
  let B := (M-k)*log 2
  have hb : 0 < B := mul_pos (by unfold k; linarith) hl
  have ha : 0 < A - B*c := by
    unfold A B k
    linarith [mul_lt_mul_of_pos_right hr hl]
  let ε := min (B/2) ((A-B*c)/10)
  have he : 0 < ε := lt_min (by linarith) (by linarith)
  have he₁ : ε ≤ B/2 := min_le_left _ _
  have he₂ : ε ≤ (A-B*c)/10 := min_le_right _ _
  let u := J*log 2 - ε
  let v := M*log 2 + ε
  let w := k*log 2 + 2*ε
  have hw : 0 < w := by unfold w; positivity
  have hv : w ≤ v := by unfold w v; unfold B at *; linarith
  have hgap : 0 < (u-2*w) - (v-w)*c := by
    unfold u v w
    unfold A B at *
    linarith [mul_nonneg he.le hc]
  have hu : 0 < u-2*w := by linarith [mul_nonneg (sub_nonneg.mpr hv) hc]
  intro m
  obtain ⟨n,hn,hn₁,hn₂,hn₃,hn₄⟩ :=
    enough_length hw hu hgap he (width μ) (2*varSum μ) (400*(m:ℝ)^2) (400*32^c)
  obtain ⟨s,hs,hu',hv',hw'⟩ := block_estimates μ M ε ht he hn hn₁
  obtain ⟨p,hp,hp₁,hp₂⟩ := choose_prime
    (Real.one_le_exp_iff.mpr (by positivity : (0:ℝ) ≤ n*w))
  let _ : Fact p.Prime := ⟨hp⟩
  have hwid : width μ < p := by
    have h : (width μ:ℝ) < p := by linarith [exp_pos (n*w)]
    exact_mod_cast h
  obtain ⟨X,Y,T,ht',hi,hu'',hv''⟩ := graph_bounds (u := n*u) (v := n*v) (w := n*w)
    μ hwid s hs hu' hv' hw' (mul_le_mul_of_nonneg_left hv (by positivity)) hp₁ hp₂
  rw [show (n:ℝ)*(u-2*w) = n*u-2*(n*w) by ring] at hn₃
  rw [show (n:ℝ)*((u-2*w)-(v-w)*c) = n*u-2*(n*w)-(n*v-n*w)*c by ring] at hn₄
  obtain ⟨h₁,h₂⟩ := graph_conclusion ht' hu'' hv'' hc hn₃ hn₄
  exact ⟨X,Y,T,ht',h₁,hi,h₂⟩

end C3c.Lower.Amp
