module

public import C3c.Lower.NoisePair
public import C3c.Lower.Independent
public import C3c.Lower.Disclosure

@[expose] public section

/-!
Carry decomposition and lift in arbitrary positive moduli. The residue
sample space need not itself be a product. We keep independent noise in
the first component, to match the scalar estimate with a carry.
-/
noncomputable section
namespace C3c.Lower.Lift
open Noise

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]
variable (m : ι → ℤ) (μ : Law α) (k : ℕ)

def joint := ((source k).iid ι).prod μ

def reduce (z : ι → ℤ) := fun i => z i % m i

def line (U : α → ι → ℤ) (W : Ω → ℤ) (p : (ι → Ω) × α) :=
  fun i => U p.2 i + m i * W (p.1 i)

def carry (U : α → ι → ℤ) (W : Ω → ℤ) (p : (ι → Ω) × α) :=
  fun i => W (p.1 i) + U p.2 i / m i

omit [Fintype ι] [DecidableEq ι] in
theorem residue (U : α → ι → ℤ) (W : Ω → ℤ) (p : (ι → Ω) × α) :
    reduce m (line m U W p) = reduce m (U p.2) := by
  funext i
  simp [reduce,line]

omit [Fintype ι] [DecidableEq ι] in
theorem decomposition (U : α → ι → ℤ) (W : Ω → ℤ) (p : (ι → Ω) × α) (i : ι) :
    line m U W p i = reduce m (U p.2) i + m i * carry m U W p i := by
  unfold line reduce carry
  rw [mul_add]
  linarith [Int.emod_add_mul_ediv (U p.2 i) (m i)]

theorem line_lower (hm : ∀ i, 0 < m i) (U : α → ι → ℤ) (W : Ω → ℤ) :
    H μ (fun x => reduce m (U x)) + Fintype.card ι * H (source k) W ≤
      H (joint (ι := ι) μ k) (line m U W) := by
  let P := joint (ι := ι) μ k
  have hd := P.disclosure Prod.snd (line m U W) (fun x => reduce m (U x))
    (reduce m) (fun p _ => (residue m U W p).symm)
  have hx : H P Prod.snd = H μ id :=
    P.H_precomp μ Prod.snd (Law.avg_snd _ μ) id
  have hr : H P (fun i => reduce m (U i.2)) = H μ (fun x => reduce m (U x)) :=
    P.H_precomp μ Prod.snd (Law.avg_snd _ μ) (fun x => reduce m (U x))
  have hc : H P (fun p => ((fun i => W (p.1 i)), p.2)) ≤
      H P (fun p => (p.2,line m U W p)) := by
    apply P.H_mono
    intro p _ q _ he
    obtain ⟨e,h⟩ := Prod.mk.inj he
    refine Prod.ext (funext fun i => ?_) e
    have heq := congrFun h i
    simp only [line, e] at heq
    exact mul_left_cancel₀ (hm i).ne' (add_left_cancel heq)
  have hprod : H P (fun p => ((fun i => W (p.1 i)), p.2)) =
      Fintype.card ι * H (source k) W + H μ id := by
    have hh := ((source k).iid ι).H_product μ (fun x i => W (x i)) id
    rw [Law.H_iid] at hh
    exact hh
  linarith

def Canonical (R : α → ι → ℤ) := ∀ p ∈ μ.support, ∀ i, 0 ≤ R p i ∧ R p i < m i

def row (R Q : α → ι → ℤ) (F : Test) (p : α) (i : ι) :=
  F.apply (R p i,Q p i)

omit [Fintype ι] [DecidableEq ι] in
theorem carry_range {R Q : α → ι → ℤ} (hR : Canonical m μ R) (hQ : Canonical m μ Q)
    (F : Test) (i : ι) :
    (∀ p ∈ μ.support, row R Q F p i / m i = 0 ∨ row R Q F p i / m i = 1) ∨
    (∀ p ∈ μ.support, row R Q F p i / m i = -1 ∨ row R Q F p i / m i = 0) := by
  cases F
  · left; intro p hp; exact Or.inl (Int.ediv_eq_zero_of_lt (hR p hp i).1 (hR p hp i).2)
  · left; intro p hp; exact Or.inl (Int.ediv_eq_zero_of_lt (hQ p hp i).1 (hQ p hp i).2)
  · left; intro p hp
    obtain ⟨hr,hr'⟩ := hR p hp i
    obtain ⟨hq,hq'⟩ := hQ p hp i
    have hm : 0 < m i := by omega
    have h₁ := (Int.le_ediv_iff_mul_le hm).mpr (show 0*m i ≤ R p i + Q p i by omega)
    have h₂ := (Int.ediv_lt_iff_lt_mul hm).mpr (show R p i + Q p i < 2*m i by omega)
    simp only [row, Test.apply]
    omega
  · right; intro p hp
    obtain ⟨hr,hr'⟩ := hR p hp i
    obtain ⟨hq,hq'⟩ := hQ p hp i
    simp only [row, Test.apply]
    by_cases h : R p i < Q p i
    · exact Or.inl (Int.ediv_eq_neg_one_of_neg_of_le (by omega) (by omega))
    · exact Or.inr (Int.ediv_eq_zero_of_lt (by omega) (by omega))

set_option maxHeartbeats 500000 in
theorem line_upper {R Q : α → ι → ℤ} (hR : Canonical m μ R) (hQ : Canonical m μ Q)
    (hk : 0 < k) (F : Test) :
    H (joint (ι := ι) μ k) (line m (row R Q F) (F.apply ∘ pair)) ≤
      H μ (fun x => reduce m (row R Q F x)) +
        Fintype.card ι * (g k + log₂ F.σ/2 + 2/N k) := by
  let P := joint (ι := ι) μ k
  let U := row R Q F
  let W := F.apply ∘ pair
  let Y := fun p : (ι → Ω) × α => reduce m (U p.2)
  let C := carry m U W
  have hr : H P Y = H μ (fun x => reduce m (U x)) :=
    P.H_precomp μ Prod.snd (Law.avg_snd _ μ) (fun x => reduce m (U x))
  have hmon : H P (line m U W) ≤ H P (fun p => (Y p,C p)) := by
    apply P.H_mono
    intro p _ q _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    funext i
    rw [decomposition, decomposition]
    exact congrArg₂ (· + ·) (congrFun h₁ i) (congrArg (m i * ·) (congrFun h₂ i))
  refine (hmon.trans (P.H_pair_le Y C)).trans (add_le_add hr.le ?_)
  refine (P.H_le_coordinates C).trans ?_
  rw [← Finset.card_univ, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun i _ => ?_
  let e := fun p : (ι → Ω) × α => (p.1 i,p.2)
  have he (r : Ω × α → ℝ) : P.avg (fun j => r (e j)) = ((source k).prod μ).avg r := by
    simp only [P,joint,Law.avg_prod,e]
    exact (source k).avg_coord i (fun w => μ.avg (fun a => r (w,a)))
  exact (P.H_precomp ((source k).prod μ) e he (fun p => W p.1 + U p.2 i / m i)).le.trans
    (test_upper hk F μ (fun p => U p i / m i) (carry_range m μ hR hQ F i))

def lifted (R Q : α → ι → ℤ) (p : (ι → Ω) × α) :=
  (line m R Z₁ p, line m Q Z₂ p)

theorem lifted_joint {R Q : α → ι → ℤ} (hm : ∀ i, 0 < m i)
    (hR : Canonical m μ R) (hQ : Canonical m μ Q) :
    H (joint (ι := ι) μ k) (lifted m R Q) =
      H μ (fun p => (R p,Q p)) + Fintype.card ι * H (source k) pair := by
  let P := joint (ι := ι) μ k
  let f := fun p : (ι → Ω) × α => ((fun i => pair (p.1 i)),(R p.2,Q p.2))
  have hc : H P f = H μ (fun p => (R p,Q p)) + Fintype.card ι * H (source k) pair := by
    rw [add_comm, ← Law.H_iid]
    exact ((source k).iid ι).H_product μ (fun x i => pair (x i)) (fun p => (R p,Q p))
  refine Eq.trans (le_antisymm ?_ ?_) hc
  · apply P.H_mono
    intro p _ q _ he
    obtain ⟨h,h'⟩ := Prod.mk.inj he
    obtain ⟨hr,hq⟩ := Prod.mk.inj h'
    apply Prod.ext <;> funext i <;> simp only [lifted, line, hr, hq]
    · rw [(Prod.mk.inj (congrFun h i)).1]
    · rw [(Prod.mk.inj (congrFun h i)).2]
  · apply P.H_mono
    intro p hp q hq he
    have h {U : α → ι → ℤ} {W : Ω → ℤ} (hu : Canonical m μ U)
        (e : line m U W p = line m U W q) :
        U p.2 = U q.2 ∧ ∀ i, W (p.1 i) = W (q.1 i) := by
      have e' := congrArg (reduce m) e
      rw [residue, residue] at e'
      have eu : U p.2 = U q.2 := by
        funext i
        have h₁ := hu p.2 (Finset.mem_product.mp hp).2 i
        have h₂ := hu q.2 (Finset.mem_product.mp hq).2 i
        simpa only [reduce, Int.emod_eq_of_lt h₁.1 h₁.2,
          Int.emod_eq_of_lt h₂.1 h₂.2] using congrFun e' i
      refine ⟨eu, fun i => ?_⟩
      have ei := congrFun e i
      simp only [line, eu] at ei
      exact mul_left_cancel₀ (hm i).ne' (add_left_cancel ei)
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    obtain ⟨hr,hs⟩ := h hR h₁
    obtain ⟨hq,ht⟩ := h hQ h₂
    exact Prod.ext (funext fun i => Prod.ext (hs i) (ht i)) (Prod.ext hr hq)

end C3c.Lower.Lift
