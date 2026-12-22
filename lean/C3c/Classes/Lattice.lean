module

public import C3c.Classes.Cells
public import C3c.Classes.Certificates
public import Mathlib.GroupTheory.Index

/-! Index calculation for a lattice correction. The ambient additive group
is the sum of the two axis images. No choice of lattice bases is needed. -/

@[expose] public section

noncomputable section
namespace C3c.Classes.Lattice
open Real AddSubgroup

variable {G : Type} [AddCommGroup G] (L : AddSubgroup (G × G))

abbrev S := AddMonoidHom.fst G G
abbrev T := AddMonoidHom.snd G G

def A := L.map S
def B := L.map T
def bits (H : AddSubgroup G) := log₂ H.index

lemma projection_dvd (F : G × G →+ G) (hF : ((A L).prod (B L)).map F = ⊤) :
    (L.map F).index * ((A L).index * (B L).index) ∣ L.index := by
  have h : L ≤ (A L).prod (B L) := by
    intro x hx
    exact ⟨⟨x,hx,rfl⟩,⟨x,hx,rfl⟩⟩
  have hd := relIndex_dvd_of_le_left ((A L).prod (B L))
    (show L ≤ (L.map F).comap F from map_le_iff_le_comap.mp le_rfl)
  rw [relIndex_comap,hF,relIndex_top_right] at hd
  rw [← index_prod, ← relIndex_mul_index h]
  exact mul_dvd_mul hd (dvd_refl _)

lemma index_bound (F : G × G →+ G) (hF : ((A L).prod (B L)).map F = ⊤)
    (h : 0 < L.index) :
    bits (A L) + bits (B L) + bits (L.map F) ≤ bits L := by
  have hd := projection_dvd L F hF
  have hp := Nat.pos_of_dvd_of_pos hd h
  have hf := pos_of_mul_pos_left hp (Nat.zero_le _)
  have hab := pos_of_mul_pos_right hp (Nat.zero_le _)
  have ha := pos_of_mul_pos_left hab (Nat.zero_le _)
  have hb := pos_of_mul_pos_right hab (Nat.zero_le _)
  have he := log₂_mono (by exact_mod_cast hp :
    (0:ℝ) < ((L.map F).index * ((A L).index * (B L).index) : ℕ))
    (by exact_mod_cast Nat.le_of_dvd h hd : _ ≤ (L.index : ℝ))
  push_cast at he
  unfold bits log₂
  unfold log₂ at he
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at he
  rw [← add_div, ← add_div, add_comm]
  exact he

lemma diagonals (hG : A L ⊔ B L = ⊤) (h : 0 < L.index) :
    bits (A L) + bits (B L) +
      max (bits (L.map (S + T))) (bits (L.map (S - T))) ≤ bits L := by
  rw [add_max, max_le_iff]
  constructor
  · apply index_bound L _ _ h
    apply (eq_top_iff' _).mpr
    intro x
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp (show x ∈ A L ⊔ B L by simp [hG])
    exact ⟨(y,z),⟨hy,hz⟩,rfl⟩
  · apply index_bound L _ _ h
    apply (eq_top_iff' _).mpr
    intro x
    obtain ⟨y,hy,z,hz,rfl⟩ := mem_sup.mp (show x ∈ A L ⊔ B L by simp [hG])
    exact ⟨(y,-z),⟨hy,(B L).neg_mem hz⟩,show y - -z = y+z by simp⟩

lemma nonneg (H : AddSubgroup G) : 0 ≤ bits H := by
  by_cases h : H.index = 0
  · simp [bits,log₂,h]
  exact div_nonneg (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h))
    (log_nonneg (by norm_num))

def cost (w : Weights) (eD : ℝ) :=
  w.a * bits (A L) + w.b * bits (B L) +
  w.c * bits (L.map (S + T)) + w.d * bits (L.map (S - T)) - w.r * bits L - eD

lemma correction_le (hG : A L ⊔ B L = ⊤) (h : 0 < L.index)
    {w : Weights} (hw : w.admissible) (ha : w.a ≤ w.r) (hb : w.b ≤ w.r)
    (hc : w.c + w.d = w.r) (eD : ℝ) : cost L w eD ≤ -eD := by
  let p := bits (L.map (S+T))
  let q := bits (L.map (S-T))
  obtain ⟨hr,_,_,hc',hd',_⟩ := hw
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left (diagonals L hG h) hr.le,
    mul_le_mul_of_nonneg_right ha (nonneg (A L)), mul_le_mul_of_nonneg_right hb (nonneg (B L)),
    mul_le_mul_of_nonneg_left (le_max_left p q) hc',
    mul_le_mul_of_nonneg_left (le_max_right p q) hd', congrArg (· * max p q) hc]

lemma three_corrections (hG : A L ⊔ B L = ⊤) (h : 0 < L.index) :
    let eD := bits (L.map (S - 2 • T))
    cost L binary eD ≤ -eD ∧ cost L product eD ≤ -eD ∧ cost L excess eD ≤ -eD := by
  intro eD
  refine ⟨correction_le L hG h binary_weights.1 ?_ ?_ ?_ eD,
    correction_le L hG h product_weights.1 ?_ ?_ ?_ eD,
    correction_le L hG h excess_weights.1 ?_ ?_ ?_ eD⟩ <;>
    norm_num [binary, product, excess, row]

end C3c.Classes.Lattice
