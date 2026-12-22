module

public import C3c.Cond292.Parent
public import C3c.Cond292.Compression

@[expose] public section

/-! Binary strings, fixed-weight flips and one common cyclic checksum. -/
noncomputable section
open Finset Real
namespace Cond292.Flip

abbrev Bit (n : ℕ) := Fin n → Bool
abbrev Mask (n k : ℕ) := ↥(univ.powersetCard k : Finset (Finset (Fin n)))
abbrev Sample (n k : ℕ) := Bit n × Mask n k
abbrev Group (n M : ℕ) := (Fin n → ZMod 2) × ZMod M
abbrev Key (n M : ℕ) := Fin n → ZMod M

variable {n k M : ℕ}

def bit (b : Bool) : ℤ := if b then 1 else 0
def changeBit (s : Mask n k) (i : Fin n) (b : Bool) := if i ∈ s.val then !b else b
def flipped (x : Sample n k) : Bit n := fun i => changeBit x.2 i (x.1 i)
def project (h : Key n M) : Vec n →+ Group n M where
  toFun v := (fun i => v i, ∑ i, (v i : ZMod M) * h i)
  map_zero' := by ext <;> simp
  map_add' v u := by ext <;> simp [add_mul,sum_add_distrib]
def left (h : Key n M) (x : Sample n k) := project h (bit ∘ x.1)
def right (h : Key n M) (x : Sample n k) := project h (bit ∘ flipped x)
def target (x : Sample n k) := (bit ∘ x.1) - 2 • (bit ∘ flipped x)
def output (h : Key n M) (x : Sample n k) := project h (target x)

lemma target_eq (h : Key n M) : left (k := k) h - 2 • right h = output h := by
  funext i
  simp only [left,right,output,target,Pi.sub_apply,Pi.smul_apply,map_sub,map_nsmul]

lemma mask_card (n k : ℕ) : Fintype.card (Mask n k) = n.choose k := by
  simp [Mask]

lemma sum_bits (s : Mask n k) (i : Fin n) (b c : Bool) :
    (bit b : ZMod 2) + bit (changeBit s i b) =
    (bit c : ZMod 2) + bit (changeBit s i c) := by
  unfold changeBit
  split <;> cases b <;> cases c <;> decide

def restrict (s : Mask n k) : Fin k ≃ ↥s.val :=
  Fintype.equivOfCardEq (by simp [(mem_powersetCard.mp s.property).2])

def active (x : Sample n k) : Bit k := fun i => x.1 (restrict x.2 i)

lemma difference (x y : Sample n k) (he : (x.2, active x) = (y.2, active y)) :
    (bit ∘ x.1) - (bit ∘ flipped x) = (bit ∘ y.1) - (bit ∘ flipped y) := by
  obtain ⟨b,s⟩ := x
  obtain ⟨c,t⟩ := y
  obtain ⟨rfl,hh⟩ := Prod.mk.inj he
  funext i
  by_cases hi : i ∈ s.val
  · obtain ⟨j,hj⟩ := (restrict s).surjective ⟨i,hi⟩
    have hb : b i = c i := by simpa [active,hj] using congrFun hh j
    simp [flipped,hb]
  · simp [flipped,changeBit,hi]

variable [NeZero M]

lemma test_bounds (μ : Law (Sample n k)) (h : Key n M) :
    μ.H (left h) ≤ n*log 2 ∧ μ.H (right h) ≤ n*log 2 ∧
    μ.H (left h + right h) ≤ log (n.choose k) + log M ∧
    μ.H (left h - right h) ≤ log (n.choose k) + k*log 2 := by
  have hn : Nonempty (Sample n k) := by
    by_contra! he
    have hh := μ.total
    simp at hh
  have hc : 0 < (n.choose k:ℝ) := by
    rw [← mask_card]
    let _ : Nonempty (Mask n k) := ⟨hn.some.2⟩
    positivity
  have hb (f : Sample n k → Bit n) : μ.H f ≤ n*log 2 := by
    simpa [Bit,log_pow] using μ.H_card_univ f
  refine ⟨(μ.H_le (g := Prod.fst) ?_).trans (hb _), (μ.H_le (g := flipped) ?_).trans (hb _),
    (μ.H_le (g := fun i => (i.2, (left h i + right h i).2)) ?_).trans ?_,
    (μ.H_le (g := fun i => (i.2, active i)) ?_).trans ?_⟩
  · intro i j he; simp [left,he]
  · intro i j he; simp [right,he]
  · intro i j he
    refine Prod.ext ?_ (Prod.mk.inj he).2
    funext a
    change (bit (i.1 a) : ZMod 2) + bit (changeBit i.2 a (i.1 a)) =
      (bit (j.1 a) : ZMod 2) + bit (changeBit j.2 a (j.1 a))
    rw [(Prod.mk.inj he).1]
    exact sum_bits _ _ _ _
  · apply (μ.H_card_univ _).trans
    rw [Fintype.card_prod,mask_card,ZMod.card,Nat.cast_mul,log_mul hc.ne' (Nat.cast_ne_zero.mpr (NeZero.ne M))]
  · intro i j he
    simp only [left,right,Pi.sub_apply,← map_sub,difference i j he]
  · apply (μ.H_card_univ _).trans
    rw [Fintype.card_prod,mask_card,Nat.cast_mul,log_mul hc.ne' (by positivity)]
    simp [Bit,log_pow]
