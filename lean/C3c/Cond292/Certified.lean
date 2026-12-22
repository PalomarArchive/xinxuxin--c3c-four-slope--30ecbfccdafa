module

public import C3c.Cond292.Integer
public import C3c.Cond292.Parent
public import C3c.Cond292.Merge

@[expose] public section

/-! The same selected edges give an integer law meeting the lower rate and
the hypotheses and conclusion of Theorem B. -/
noncomputable section
namespace Cond292
variable {Ω : Type} [Fintype Ω] {L : ℕ} (μ : Law Ω) (S T : Ω → Vec L)

open Hash

def IntegerChild (b p : ℕ) (δ c : ℝ) : Prop :=
  let s := sample S T μ b δ
  let U := left S T s
  let V := right S T s
  ∃ (a : ℕ) (h : Matrix p (b*L) a) (y : Tag p a × Tag p a)
      (e : Finset (Edges S T s)) (h₀ : 0 < e.card) (f : Vec (b*L) →+ ℤ),
    let X := fun i : e => f (U i.val)
    let Y := fun i : e => f (V i.val)
    let Q := (Law.uniform e h₀).profile X Y
    (∀ i ∈ e, tags U V h i = y) ∧ Function.Injective (X - 2 • Y) ∧
      Q = child U V e h₀ ∧ (μ.profile S T).transfer Q L b 0.000004 ∧
      0 < c * Q.M ∧ c * Q.M ≤ Q.d ∧ Q.d ≤ 292/171 * Q.M

lemma integer_child {b p : ℕ} {δ c : ℝ} (hL : 0 < L)
    (hm : (μ.profile S T).margin L) (hb : 0 < b)
    (h : Realization S T μ b p δ 0.000004 c) : IntegerChild μ S T b p δ c := by
  obtain ⟨a,k,y,e,h₀,ht,hi,h₉,hp,hd⟩ := h
  let s := sample S T μ b δ
  let U := left S T s
  let V := right S T s
  let X (i : e) := U i.val
  let Y (i : e) := V i.val
  let ν := Law.uniform e h₀
  obtain ⟨f,hq,hf⟩ := integer_profile ν X Y
  refine ⟨a,k,y,e,h₀,f,ht,?_,hq,?_⟩
  · intro i j hij
    exact Subtype.ext (hi i.property j.property (hf i j hij))
  · let Q := ν.profile (f ∘ X) (f ∘ Y)
    change (μ.profile S T).transfer Q L b 0.000004 ∧
      0 < c * Q.M ∧ c * Q.M ≤ Q.d ∧ Q.d ≤ 292/171 * Q.M
    unfold Q
    rw [hq]
    exact ⟨h₉,hp,hd,transfer_bound hL hm (by exact_mod_cast hb) le_rfl h₉ (ν.target_le_joint X Y)⟩

def Certified (m : Moduli L) (c : ℝ) : Prop :=
  μ.A1 m S ∧ μ.A2 m S T ∧ (μ.profile S T).margin L ∧
    (μ.profile S T).M < (μ.profile S T).d ∧ c < (μ.profile S T).A ∧
    ∃ (p : ℕ) (δ : ℝ), Nat.Prime p ∧ 0 < δ ∧ ∀ N : ℕ, ∃ b : ℕ,
      N ≤ b ∧ 0 < b ∧ IntegerChild μ S T b p δ c

lemma certify {m : Moduli L} {c : ℝ} (hL : 0 < L) (h : Attains μ m S T c) :
    Certified μ S T m c := by
  obtain ⟨ha,hb,hd,hc,p,δ,hp,he,h⟩ := h
  have hm := μ.margin_of_A1_A2 hL m S T ha hb
  refine ⟨ha,hb,hm,hd,hc,p,δ,hp,he,fun N => ?_⟩
  obtain ⟨b,hn,hb',hs⟩ := h N
  exact ⟨b,hn,hb',integer_child μ S T hL hm hb' hs⟩

end Cond292
