module

public import C3c.Lower.Residue

@[expose] public section
/-! Upper bounds for the four test projections. The sum requires only
the string of w's and the extra m binary and l quinary coordinates. -/
noncomputable section
namespace C3c.Lower.Mixed
open Proj Finset Amp Noise
open scoped Classical

theorem H_binary (f : Sample → ℤ) (hf : ∀ p ∈ fairTable, f p = 0 ∨ f p = 1) :
    H draw f ≤ 1 := by
  have h := draw.H_le_log (f := f) (s := {0,1}) (n := 2)
    (fun p hp => by simpa using hf p ((mem_draw _).mp hp)) (by decide)
  simpa [log₂,div_self (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'] using h

theorem H_da : H draw da ≤ 1+I := by
  refine le_trans (draw.H_mono (f := fun p => (bit p,ia p)) ?_)
    ((draw.H_pair_le bit ia).trans (add_le_add (H_binary _ (fun p hp =>
      (sample_checks _ hp).1)) H_ia.le))
  intro p _ q _ he
  obtain ⟨hb,hi⟩ := Prod.mk.inj he
  change bit p + 2*(1-2*bit p)*ia p = bit q + 2*(1-2*bit q)*ia q
  rw [hb,hi]

theorem H_db : H draw db ≤ 1+G := by
  refine le_trans (draw.H_mono (f := fun p => (other p,ja p)) ?_)
    ((draw.H_pair_le other ja).trans (add_le_add (H_binary _ (fun p hp =>
      (sample_checks _ hp).2.1)) H_ja.le))
  intro p _ q _ he
  obtain ⟨hb,hi⟩ := Prod.mk.inj he
  change other p + 2*(1-2*other p)*ja p = other q + 2*(1-2*other q)*ja q
  rw [hb,hi]

variable {d m l r : ℕ}
theorem H_extra {α : Type} (μ : Law α) (f : α → Row m 2 × Row l 5) :
    H μ f ≤ m + l*log₂ 5 := by
  have h := μ.H_le_log (f := f) (s := univ) (fun _ _ => mem_univ _) (le_refl _)
  refine h.trans (le_of_eq ?_)
  simp only [Row,card_univ,Fintype.card_prod,Fintype.card_fun,ZMod.card,Fintype.card_fin,
    Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat, log₂]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  have ht := (Real.log_pos (by norm_num : (1:ℝ)<2)).ne'
  field_simp

theorem H_project (M : Mat d m l) (f : Sample → ℤ) :
    H (words (d+m)) (fun p => project r M (read f p)) ≤ ↑(d+m)*H draw f := by
  rw [← H_words]
  exact Law.H_mono _ (fun _ _ _ _ h => congrArg (project r M) h)

def sumDigit (p : Sample) := da p + db p

theorem H_sum (M : Mat d m l) :
    H (words (d+m)) (fun p => project r M (read sumDigit p)) ≤
      ↑(d+m)*Hw + (m + l*log₂ 5) := by
  let P := words (d+m)
  let f := fun p => extra M (read sumDigit p)
  refine le_trans (P.H_mono (f := fun p => (read wa p,f p)) ?_)
    ((P.H_pair_le (read wa) f).trans (add_le_add ?_ (H_extra _ _)))
  · intro p hp q hq he
    obtain ⟨hw,hf⟩ := Prod.mk.inj he
    apply determined M _ hf
    funext i
    apply (ZMod.intCast_eq_intCast_iff' _ _ 2).mpr
    exact (sample_checks _ (valid_word p hp i)).2.2.2.2.2.trans ((congrFun hw i).trans
      (sample_checks _ (valid_word q hq i)).2.2.2.2.2.symm)
  · exact (H_words wa).le.trans (by rw [H_wa])

def first (r : ℕ) (M : Mat d m l) := fun p => project r M (read da p)
def second (r : ℕ) (M : Mat d m l) := fun p => project r M (read db p)

def testDigit (F : Test) (p : Sample) := F.apply (da p, db p)

theorem row_proj (M : Mat d m l) (F : Test) (p : Word (d+m)) :
    Lift.reduce modulus (Lift.row (first r M) (second r M) F p) =
      project r M (read (testDigit F) p) := by
  have h := projected_linear (r := r) M (read da p) (read db p)
  cases F
  · simpa only [one_mul,zero_mul,add_zero] using! h 1 0
  · simpa only [one_mul,zero_mul,zero_add] using! h 0 1
  · simpa only [one_mul] using! h 1 1
  · simpa only [one_mul,neg_one_mul,← sub_eq_add_neg] using! h 1 (-1)

theorem output_proj (M : Mat d m l) (p : Word (d+m)) :
    Lift.reduce modulus (fun i => first r M p i - 2*second r M p i) = output r M p := by
  simpa only [one_mul,neg_mul,← sub_eq_add_neg] using!
    projected_linear (r := r) M (read da p) (read db p) 1 (-2)

def base : Test → ℝ
  | .s => 1+I
  | .t => 1+G
  | .plus => Hw+e₀
  | .minus => Q

theorem test_residue (M : Mat d m l) (F : Test) {δ : ℝ} (hp : 0 ≤ δ)
    (h : (m:ℝ)+l*log₂ 5 ≤ ↑(d+m)*(e₀+δ)) :
    H (words (d+m)) (fun p => Lift.reduce modulus
      (Lift.row (first r M) (second r M) F p)) ≤ ↑(d+m)*(base F + δ) := by
  simp_rw [row_proj]
  cases F
  · exact (H_project M da).trans (mul_le_mul_of_nonneg_left
      (H_da.trans (le_add_of_nonneg_right hp)) (by positivity))
  · exact (H_project M db).trans (mul_le_mul_of_nonneg_left
      (H_db.trans (le_add_of_nonneg_right hp)) (by positivity))
  · exact (H_sum M).trans (by simp only [base]; linarith)
  · exact (H_project M (fun p => da p - db p)).trans (mul_le_mul_of_nonneg_left
      (H_difference.trans (le_add_of_nonneg_right hp)) (by positivity))

end C3c.Lower.Mixed
