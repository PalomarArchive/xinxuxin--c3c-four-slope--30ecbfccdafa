module

public import C3c.Classes.R3Entropy

/-! The binary image and the correction determine each axis. -/
@[expose] public section
noncomputable section
namespace C3c.Classes.R3
open C3c.Lower Mixed Proj Amp Finset
open scoped Classical

variable {n : ℕ} (B : Data n)

/-- Restrict the decoder's auxiliary alphabet to the observed strings. -/
theorem Data.defect (h : Source B.μ) (a c : Sample → ℤ)
    (hd : ∀ p ∈ fairTable, ∀ q ∈ fairTable,
      a p % 2 = a q % 2 → c p = c q → a p = a q)
    {Y : Type} [Fintype Y] (y : B.μ.support → Y)
    (hy : ∀ p q, y p = y q → (B.π (read a p.val)).1 = (B.π (read a q.val)).1) :
    (onSupport B.μ).cond (fun p => B.π (read a p.val)) y ≤ n * H draw c := by
  let U : B.μ.support → B.μ.support.image (read c) :=
    fun p => ⟨read c p.val, mem_image_of_mem _ p.property⟩
  have hu : (onSupport B.μ).H U = (onSupport B.μ).H (fun p => read c p.val) :=
    (onSupport B.μ).equiv fun _ _ => Subtype.ext_iff
  rw [entropy_bridge] at hu
  refine ((onSupport B.μ).decoder (U := U) ?_).trans (hu.le.trans (h.read_le c))
  intro p q e ec
  have he := hy p q e
  rw [B.binary,B.binary] at he
  apply congrArg B.π
  funext i
  exact hd _ (h.valid _ p.property i) _ (h.valid _ q.property i)
    ((ZMod.intCast_eq_intCast_iff' _ _ 2).mp (congrFun he i))
    (congrFun (congrArg Subtype.val ec) i)

theorem length_eq (k : ℕ) : (L k : ℝ) = γ * N k := by
  norm_num [N,L,γ]
  ring

theorem Data.axes (h : Source B.μ) :
    B.P.s ≤ n * (1+I) ∧ B.P.t ≤ n * (1+G) := by
  have bound (a : Sample → ℤ) :
      (onSupport B.μ).H (fun p => B.π (read a p.val)) ≤ n * H draw a := by
    rw [entropy_bridge B.μ (fun p => B.π (read a p))]
    exact (B.μ.H_mono (fun _ _ _ _ e => congrArg B.π e)).trans (h.read_le a)
  exact ⟨(bound da).trans (mul_le_mul_of_nonneg_left H_da (by positivity)),
    (bound db).trans (mul_le_mul_of_nonneg_left H_db (by positivity))⟩

theorem Data.conditions {k : ℕ} (A : Data (N k)) (h : Source A.μ) (hk : 0 < k) :
    A.Conditions (L k) := by
  let φ : Group (N k) (rows₄ (N k)) (rows₅ (N k)) →+ Bits (N k) := AddMonoidHom.fst _ _
  let ν := onSupport A.μ
  have hn : (0:ℝ) ≤ N k := by positivity
  have hl : 1.8 * (N k:ℝ) ≤ L k := by
    rw [length_eq]
    exact mul_le_mul_of_nonneg_right (by norm_num [γ]) hn
  have hi : N k * H draw ia ≤ (1/50000:ℝ) * L k := by
    rw [H_ia]
    linarith only [hn,hl,mul_le_mul_of_nonneg_left bounds_I.2 hn]
  have hj : N k * H draw ja ≤ (1/50000:ℝ) * L k := by
    rw [H_ja]
    linarith only [hn,hl,mul_le_mul_of_nonneg_left bounds_G.2 hn]
  let W := fun p => φ (A.R p - A.Q p)
  have ld : ∀ p ∈ fairTable, ∀ q ∈ fairTable,
      da p % 2 = da q % 2 → ia p = ia q → da p = da q := by decide +kernel
  have hb : Bin ν A.R A.Q (1/50000) (L k) := by
    refine ⟨N k,φ,?_⟩
    constructor
    · refine (A.defect h da ia ld (fun i => (A.Q i,W i)) ?_).trans hi
      intro p q e
      obtain ⟨eq,ew⟩ := Prod.mk.inj e
      simp only [W,map_sub,eq] at ew
      exact sub_left_inj.mp ew
    · refine (A.defect h db ja (by decide +kernel) (fun i => (A.R i,W i)) ?_).trans hj
      intro p q e
      obtain ⟨eq,ew⟩ := Prod.mk.inj e
      simp only [W,map_sub,eq] at ew
      exact sub_right_inj.mp ew
  have h₁ : (N k:ℝ) ≤ L k ∧ ν.cond A.R (φ ∘ A.R) ≤ L k / 20 := by
    refine ⟨by linarith only [hn,hl], (A.defect h da ia ld (φ ∘ A.R) (fun _ _ e => e)).trans ?_⟩
    linarith only [hi,hl,hn]
  have hp : Blocks ν A.R A.Q (L k) :=
    Blocks.leaf (by positivity) (Or.inl ⟨N k,φ,h₁⟩)
  refine ⟨show 0 < L k by unfold L; positivity, by norm_num [u,x], hb, h₁,
    hp, ⟨L k,le_rfl,hp⟩, ?_⟩
  have hd : A.P.D ≤ A.P.s + A.P.t := by
    refine le_trans (ν.mono ?_) (ν.subadd A.R A.Q)
    intro p q e
    rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2]
  change A.P.D - (A.P.s + A.P.t) / 2 ≤ 2 * L k
  obtain ⟨hs,ht⟩ := A.axes h
  linarith only [hn,hl,hd,hs,ht,mul_le_mul_of_nonneg_left bounds_I.2 hn,
    mul_le_mul_of_nonneg_left bounds_G.2 hn]

end C3c.Classes.R3
