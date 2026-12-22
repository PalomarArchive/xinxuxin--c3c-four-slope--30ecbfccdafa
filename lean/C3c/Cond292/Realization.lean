module

public import C3c.Cond292.Blocks

@[expose] public section

/-! Existence of a simultaneous realization for any fixed parent.
In particular, no rationality of the atom probabilities is needed. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Cond292.Hash
variable {Ω : Type} [Fintype Ω] {L : ℕ} (S T : Ω → Vec L) (μ : Law Ω)

def sample (b : ℕ) (δ : ℝ) := μ.typical (readings S T μ) b (δ/4)

lemma block_size (b : ℕ) (δ : ℝ) (hb : 0 < b) (he : 0 < δ)
    (hb' : 17 ≤ exp ((b:ℝ)*(δ/2)))
    (hvar : 2 * ∑ r, μ.variance (readings S T μ r) ≤ b*(δ/4)^2) :
    exp (b*((μ.profile S T).j - δ)) ≤ Fintype.card (Edges S T (sample S T μ b δ)) := by
  rw [Fintype.card_coe]
  let F i := (S i,T i)
  have hl := μ.typical_mass (readings S T μ) b (δ/4) hb (by positivity) hvar
  apply le_trans _ ((μ.iid b).edge_lower (edge S T) _ (b*(μ.H F-δ/4)) hl (by
    intro x hx
    rw [← neg_mul]
    exact (μ.typical_bounds (readings S T μ) b (δ/4) F (edge S T)
      (edge_eq S T) none rfl x hx).2))
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  apply le_trans (mul_le_mul_of_nonneg_left (show 2 ≤ exp (b*(δ/2)) by linarith) (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  change (b:ℝ)*(μ.H F - δ) + _ ≤ _
  linarith only [mul_pos (show (0:ℝ) < b by exact_mod_cast hb) he]

lemma block_fiber (b : ℕ) (δ : ℝ) (G : Ω → Vec L) (j : Obs)
    (hj : readings S T μ j = μ.info G)
    (U : Edges S T (sample S T μ b δ) → Vec (b*L))
    (hu : ∀ x (i : Edges S T (sample S T μ b δ)), edge S T x = i.val → block G x = U i)
    (i : Edges S T (sample S T μ b δ)) :
    ((fiber U i).card:ℝ) ≤ exp (b*((μ.profile S T).j - μ.H G + δ/2)) := by
  let F i := (S i,T i)
  have h₁ (x) (hx : x ∈ sample S T μ b δ) :=
    (μ.typical_bounds (readings S T μ) b (δ/4) F (edge S T) (edge_eq S T) none rfl x hx).1
  have h₂ (x) (hx : x ∈ sample S T μ b δ) :=
    (μ.typical_bounds (readings S T μ) b (δ/4) G (block G) (block_eq G) j hj x hx).2
  simp only [neg_mul] at h₁ h₂
  apply le_trans ((μ.iid b).fiber_upper (edge S T) (block G) _ U _ _ hu h₁ h₂ i)
  apply le_of_eq
  congr 1
  change _ = (b:ℝ)*(μ.H F - μ.H G + δ/2)
  ring

lemma block_images (b : ℕ) (δ : ℝ) (he : 0 < δ) (r : Fin 4) :
    let s := sample S T μ b δ
    ((univ.image (tests (left S T s) (right S T s) r)).card:ℝ) ≤
      exp (b*((μ.profile S T).M+δ)) := by
  dsimp only
  apply (μ.iid b).projection_upper (edge S T) (block (tests S T r)) _ _ _ (test_commute S T _ r)
  intro x hx
  have h := (μ.typical_bounds (readings S T μ) b (δ/4) (tests S T r)
    (block (tests S T r)) (block_eq _) (some (some r)) rfl x hx).1
  apply le_trans _ h
  rw [exp_le_exp, neg_mul]
  exact neg_le_neg (mul_le_mul_of_nonneg_left (by linarith [(max_test S T μ).1 r])
    (Nat.cast_nonneg _))

/-- The child is a uniform subset of one label pair of a common linear hash. -/
def Realization (b p : ℕ) (δ η c : ℝ) : Prop :=
  let s := sample S T μ b δ
  let U := left S T s
  let V := right S T s
  ∃ (a : ℕ) (h : Matrix p (b*L) a) (y : Tag p a × Tag p a)
      (e : Finset (Edges S T s)) (h₀ : 0 < e.card),
    let Q := child U V e h₀
    (∀ i ∈ e, tags U V h i = y) ∧ Set.InjOn (U - 2 • V) e ∧
    (μ.profile S T).transfer Q L b η ∧ 0 < c * Q.M ∧ c * Q.M ≤ Q.d

lemma long_block (p : ℕ) (δ W : ℝ) (hd : 0 < δ) (N : ℕ) :
    ∃ b : ℕ, N ≤ b ∧ 0 < b ∧ 17 ≤ exp ((b:ℝ)*(δ/2)) ∧ log p ≤ b*δ ∧
      2*W ≤ b*(δ/4)^2 := by
  obtain ⟨b,hb⟩ := exists_nat_gt
    (max (N:ℝ) (max (log 17 / (δ/2)) (max (log p / δ) (2*W / (δ/4)^2))))
  simp only [max_lt_iff] at hb
  have hn : N < b := by exact_mod_cast hb.1
  exact ⟨b,hn.le,by omega,(log_le_iff_le_exp (by norm_num : (0:ℝ) < 17)).mp
    ((div_lt_iff₀ (by positivity)).mp hb.2.1).le, ((div_lt_iff₀ hd).mp hb.2.2.1).le,
    ((div_lt_iff₀ (by positivity)).mp hb.2.2.2).le⟩

/-- C10. A fixed prime works for arbitrarily long blocks at any rate below Φ. -/
theorem realize (hL : 0 < L) {η c : ℝ} (hη : 0 < η) (hc : 0 < c)
    (hd : (μ.profile S T).M < (μ.profile S T).d) (hr : c < (μ.profile S T).A) :
    ∃ (p : ℕ) (δ : ℝ), Nat.Prime p ∧ 0 < δ ∧ ∀ N : ℕ, ∃ b : ℕ,
      N ≤ b ∧ 0 < b ∧ Realization S T μ b p δ η c := by
  let P := μ.profile S T
  have hk : 0 ≤ P.k := sub_nonneg.mpr (μ.target_le_joint S T)
  have hm : 0 < P.M - P.k := by
    unfold Profile.k
    dsimp only [P]
    linarith [μ.joint_le_twice S T]
  obtain ⟨δ,hδ,h₁,h₂,h₃⟩ := choose_error P L hm hc hr hL hη
  obtain ⟨p,hp,hfaith⟩ := faithful_prime S T
  let : Fact p.Prime := ⟨hp⟩
  refine ⟨p,δ,hp,hδ,fun N => ?_⟩
  obtain ⟨b,hn,hb,hbig,hlog,hvar⟩ :=
    long_block p δ (∑ r, μ.variance (readings S T μ r)) hδ N
  let s := sample S T μ b δ
  obtain ⟨t,ht⟩ := (max_test S T μ).2
  refine ⟨b,hn,hb,amplify (left S T s) (right S T s) P L b η c δ t
    (edge_inj S T s) (block_separates S T s hfaith) hd hk hc hδ h₁ h₂ h₃
    (by exact_mod_cast hb) hbig hlog (block_size S T μ b δ hb hδ hbig hvar) ?_ ?_
    (block_images S T μ b δ hδ)⟩
  · exact block_fiber S T μ b δ (S - 2 • T) (some none) rfl _ (target_commute S T s)
  · intro i
    apply le_trans (block_fiber S T μ b δ (tests S T t) (some (some t)) rfl _
      (test_commute S T s t) i)
    rw [ht, exp_le_exp]
    exact mul_le_mul_of_nonneg_left (by dsimp [P]; linarith) (Nat.cast_nonneg _)

end Cond292.Hash
