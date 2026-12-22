module

public import C3c.Lower.Gaussian
public import C3c.Lower.Product
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section
/-! The vector form of L-GaussUB. Eliminate one coordinate at a time.
A sum of squares records the effect of earlier unit-cell errors on the
remaining prediction errors. No density or differential entropy is needed. -/

noncomputable section
namespace C3c.Lower.Gaussian
open Matrix Finset Real

variable {n : ℕ}

theorem eliminate (A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (h : 0 < A 0 0) :
    A.det = A 0 0 * (Matrix.of (fun i j : Fin n =>
      A i.succ j.succ - A i.succ 0 / A 0 0 * A 0 j.succ)).det := by
  let B := fun (s : Finset (Fin (n+1))) => Matrix.of fun i j =>
    if i ∈ s then A i j - A i 0 / A 0 0 * A 0 j else A i j
  have he (s : Finset (Fin (n+1))) (hs : 0 ∉ s) : (B s).det = A.det := by
    induction s using Finset.induction_on with
    | empty => simp [B]; rfl
    | @insert i s hi ih =>
      simp only [mem_insert,not_or] at hs
      have he : B (insert i s) =
          (B s).updateRow i (B s i + (-(A i 0 / A 0 0)) • B s 0) := by
        ext j k
        by_cases hj : j = i
        · subst j
          simp [updateRow_self,B,hi,hs.2,sub_eq_add_neg]
        · rw [updateRow_ne hj]
          simp [B,hj]
      rw [he,det_updateRow_add_smul_self _ (Ne.symm hs.1),ih hs.2]
  rw [← he (univ.erase 0) (notMem_erase _ _),det_succ_column_zero,sum_eq_single 0]
  · simp only [B,of_apply,notMem_erase,↓reduceIte,Fin.val_zero,pow_zero,one_mul]
    congr 2
    ext i j
    simp
  · intro i _ hi
    simp [B,hi,div_mul_cancel₀ _ h.ne']
  · simp

variable {α : Type*} {p : ℕ} (μ : Law α)

def gram (E : Fin n → α → ℝ) (U : Fin n → Fin p → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => μ.avg (fun x => E i x * E j x) +
    (∑ k, U i k * U j k)/12 + if i = j then 1/12 else 0

theorem gram_diag (E : Fin n → α → ℝ) (U : Fin n → Fin p → ℝ) (i : Fin n) :
    μ.avg (fun x => E i x ^ 2) + 1/12 ≤ gram μ E U i i := by
  simp only [gram,of_apply,sq,↓reduceIte]
  linarith [sum_nonneg (s := univ) (f := fun k => U i k * U i k)
    (fun k _ => mul_self_nonneg _)]

theorem gram_pos (E : Fin n → α → ℝ) (U : Fin n → Fin p → ℝ) (i : Fin n) :
    0 < gram μ E U i i := by
  have he := μ.avg_mono (f := fun _ => 0) (g := fun x => E i x ^ 2) (fun _ _ => sq_nonneg _)
  rw [μ.avg_const] at he
  exact lt_of_lt_of_le (by linarith) (gram_diag μ E U i)

def residual (E : Fin (n+1) → α → ℝ) (c : Fin n → ℝ) :=
  fun (i : Fin n) x => E i.succ x - c i * E 0 x
def history (U : Fin (n+1) → Fin p → ℝ) (c : Fin n → ℝ) :=
  fun (i : Fin n) => Fin.cons (α := fun _ => ℝ) (c i) (fun k => U i.succ k - c i * U 0 k)

theorem cross (E : Fin (n+1) → α → ℝ) (U : Fin (n+1) → Fin p → ℝ)
    (c : Fin n → ℝ) (i j : Fin n) :
    gram μ (residual E c) (history U c) i j =
      gram μ E U i.succ j.succ - c i * gram μ E U 0 j.succ -
        c j * gram μ E U i.succ 0 + c i * c j * gram μ E U 0 0 := by
  have he (a b x y : ℝ) : (a-c i*x)*(b-c j*y) =
      a*b - c i*(x*b) - c j*(a*y) + c i*c j*(x*y) := by ring
  simp only [gram,of_apply,history,residual,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Fin.succ_inj,Fin.succ_ne_zero,Ne.symm (Fin.succ_ne_zero j),↓reduceIte]
  simp only [he,Law.avg_add,Law.avg_sub,Law.avg_mul,sum_add_distrib,sum_sub_distrib,← mul_sum]
  ring

theorem gram_det (E : Fin (n+1) → α → ℝ) (U : Fin (n+1) → Fin p → ℝ) :
    let c := fun i : Fin n => gram μ E U i.succ 0 / gram μ E U 0 0
    (gram μ E U).det = gram μ E U 0 0 * (gram μ (residual E c) (history U c)).det := by
  intro c
  have hp := gram_pos μ E U 0
  rw [eliminate _ hp]
  congr 2
  ext i j
  rw [of_apply,cross]
  have hh : c i * gram μ E U 0 0 = gram μ E U i.succ 0 := div_mul_cancel₀ _ hp.ne'
  change _ - c i * _ = _
  linarith [congrArg (fun x => c j*x) hh]

def err {β : Type} (Z : α → Fin n → ℤ) (V : α → β) (ψ : β → Fin n → ℝ) :=
  fun (i : Fin n) x => (Z x i : ℝ) - ψ (V x) i

def volume (A : Matrix (Fin n) (Fin n) ℝ) := (2*π*exp 1)^n * A.det

theorem vector_code {β : Type} (Z : α → Fin n → ℤ) (V : α → β) (ψ : β → Fin n → ℝ)
    (U : Fin n → Fin p → ℝ) :
    let a := volume (gram μ (err Z V ψ) U)
    0 < a ∧ H μ (fun x => (Z x,V x)) ≤ H μ V + log₂ a/2 := by
  induction n generalizing β p with
  | zero =>
    simp only [volume,pow_zero,det_isEmpty,one_mul,log₂,log_one,zero_div,add_zero]
    exact ⟨by norm_num, μ.H_mono (fun _ _ _ _ h => Prod.ext (Subsingleton.elim _ _) h)⟩
  | succ n ih =>
    let E := err Z V ψ
    let a := gram μ E U 0 0
    have ha : 0 < a := gram_pos μ E U 0
    let c := fun i : Fin n => gram μ E U i.succ 0 / a
    let V' := fun x => (Z x 0,V x)
    let Z' := fun x (i : Fin n) => Z x i.succ
    let ψ' := fun w : ℤ × β => fun i : Fin n =>
      ψ w.2 i.succ + c i * ((w.1:ℝ) - ψ w.2 0)
    have h₁ : H μ V' ≤ H μ V + log₂ (2*π*exp 1*a)/2 := by
      refine gauss_conditional μ V' Prod.snd Prod.fst (fun i j hv hz => Prod.ext hz hv)
        (fun v => ψ v 0) ha ?_
      exact gram_diag μ E U 0
    have h₂ := ih Z' V' ψ' (history U c)
    have he : err Z' V' ψ' = residual E c := by
      funext i x
      simp only [err,Z',V',ψ',residual,E]
      ring
    rw [he] at h₂
    let b := volume (gram μ (residual E c) (history U c))
    have hb : 0 < b := h₂.1
    have h₃ : H μ (fun x => (Z x,V x)) ≤ H μ (fun x => (Z' x,V' x)) := by
      apply μ.H_mono
      intro x _ y _ h
      obtain ⟨hz,hv⟩ := Prod.mk.inj h
      obtain ⟨h₀,hv'⟩ := Prod.mk.inj hv
      exact Prod.ext (funext fun i => Fin.cases h₀ (fun j => congrFun hz j) i) hv'
    have h₄ : volume (gram μ E U) = (2*π*exp 1*a)*b := by
      unfold b volume
      rw [gram_det,pow_succ]
      change _ * (a * (gram μ (residual E c) (history U c)).det) = _
      ring
    change 0 < volume (gram μ E U) ∧ _ ≤ _ + log₂ (volume (gram μ E U))/2
    rw [h₄,log₂,Real.log_mul (by positivity) hb.ne',add_div]
    exact ⟨by positivity,by unfold log₂ at h₁ h₂; unfold b; linarith [h₂.2]⟩

def covariance (E : Fin n → α → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => μ.avg (fun x => (E i x - μ.avg (E i)) * (E j x - μ.avg (E j)))

/-- L-GaussUB for finite laws, with an arbitrary real predictor on the
side information. The covariance is centered even for a biased predictor. -/
theorem gauss_vector {β : Type} (Z : α → Fin n → ℤ) (V : α → β) (ψ : β → Fin n → ℝ) :
    condH μ Z V ≤ log₂ ((2*π*exp 1)^n *
      (covariance μ (err Z V ψ) + (1/12:ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ)).det)/2 := by
  let E := err Z V ψ
  let ψ' := fun v i => ψ v i + μ.avg (E i)
  have he : err Z V ψ' = fun i x => E i x - μ.avg (E i) := by
    funext i x
    simp only [ψ',E,err]
    ring
  let U := fun (_ : Fin n) (_ : Fin 0) => (0:ℝ)
  have h := (vector_code μ Z V ψ' U).2
  have heq : gram μ (err Z V ψ') U =
      covariance μ (err Z V ψ) + (1/12:ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
    rw [he]
    ext i j
    simp [gram,covariance,Matrix.one_apply,E]
  rw [heq] at h
  unfold condH
  exact sub_le_iff_le_add'.mpr h

end C3c.Lower.Gaussian
