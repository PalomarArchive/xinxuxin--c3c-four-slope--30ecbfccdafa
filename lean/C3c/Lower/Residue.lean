module

public import C3c.Lower.MixedCollision

@[expose] public section
/-! Simultaneous typicality of E,i,j and selection of a single pair of matrices. -/
noncomputable section
namespace C3c.Lower.Mixed
open Proj Finset Amp
open scoped Classical

def feature : Option Bool → Sample → ℤ
  | none => ea
  | some false => ia
  | some true => ja

def variance := ∑ j, draw.avg (fun p => (draw.centredInfo (feature j) p)^2)
abbrev words (n : ℕ) := draw.iid (Fin n)

variable {n d m l r : ℕ}

theorem typical_words {ε η : ℝ} (he : 0 < ε) (hn : 0 < n)
    (hv : variance ≤ η*n*ε^2) :
    ∃ s ⊆ (words n).support, 1-η ≤ (words n).weight s ∧
      ((s.image corrections).card:ℝ) ≤ Real.exp (n*((I+G)*Real.log 2+2*ε)) ∧
      ((s.image (read ea)).card:ℝ) ≤ Real.exp (n*(e₀*Real.log 2+ε)) := by
  obtain ⟨s,hs,hw,ht⟩ := draw.typical_mass (fun j => draw.centredInfo (feature j))
    (fun j => draw.info_mean _) n ε η he hn hv
  have hc (j) : ((s.image (read (feature j))).card:ℝ) ≤
      Real.exp (n*(H draw (feature j)*Real.log 2+ε)) := by
    have h := (words n).count_images (read (feature j)) s hs
      (r := n*(H draw (feature j)*Real.log 2+ε)) (by
        intro p hp
        have h := draw.typical_prob (feature j) (ε := ε) p (hs hp)
          (by simpa [Law.typical] using ht p hp j)
        rw [Fintype.card_fin,neg_mul] at h
        exact h.1)
    convert h using 2
    congr 1
    ext p
    simp
  refine ⟨s,hs,hw,?_,by simpa only [feature,H_ea] using hc none⟩
  have hh : s.image corrections ⊆ (s.image (read ia)) ×ˢ (s.image (read ja)) := by
    intro p hp
    obtain ⟨q,hq,rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hq,mem_image_of_mem _ hq⟩
  refine le_trans (Nat.cast_le.mpr (card_le_card hh)) ?_
  rw [card_product,Nat.cast_mul]
  refine le_trans (mul_le_mul (hc (some false)) (hc (some true)) (by positivity)
    (Real.exp_pos _).le) ?_
  rw [← Real.exp_add,feature,feature,H_ia,H_ja]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem valid_word (p : Word n) (hp : p ∈ (words n).support) : Valid p :=
  fun i => (mem_draw _).mp (Fintype.mem_piFinset.mp hp i)

theorem word_count (n : ℕ) : ((words n).support.card:ℝ) ≤ (2:ℝ)^(4*(n:ℝ)) := by
  have hc : draw.support.card = 16 := by decide +kernel
  change ((Fintype.piFinset fun _ : Fin n => draw.support).card:ℝ) ≤ _
  rw [Fintype.card_piFinset]
  simp only [hc,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]
  norm_num

theorem H_words {β : Type} (f : Sample → β) :
    H (words n) (read f) = n*H draw f := by
  have h := draw.H_iid (ι := Fin n) f
  rw [Fintype.card_fin] at h
  exact h

theorem select_matrices {ε η : ℝ} (he : 0 < ε) (hp : 0 ≤ η) (hn : 0 < d+m)
    (hv : variance ≤ η*↑(d+m)*ε^2)
    (h₁ : Real.exp (↑(d+m)*((I+G)*Real.log 2+2*ε)) * (1/(5:ℝ)^l) ≤ η/2)
    (h₂ : Real.exp (↑(d+m)*(e₀*Real.log 2+ε)) * (1/(2:ℝ)^m * (1/(5:ℝ)^l)) ≤ η/2) :
    ∃ M : Mat d m l,
      ↑(d+m)*(1+e₀) ≤ H (words (d+m)) (output r M) + 1 + 4*η*(4*↑(d+m)) ∧
      ↑(d+m)*(1+U₀) ≤ H (words (d+m)) (inputs r M) + 1 + 4*η*(4*↑(d+m)) := by
  obtain ⟨s,hs,hw,hc,ht⟩ := typical_words he hn hv
  have hs' : ∀ i ∈ s, Valid i := fun i hi => valid_word i (hs hi)
  have hc' := (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 1/(5:ℝ)^l)).trans h₁
  have ht' := (mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ 1/(2:ℝ)^m * (1/(5:ℝ)^l))).trans h₂
  obtain ⟨M,h,h'⟩ := decoding (words (d+m)) (matrices d m l) s hs
    (read msg) (output r) id (inputs r) hp (by positivity : 0 ≤ 4*(↑(d+m):ℝ))
    hw (word_count _) (fun i hi => (target_collisions s hs' i hi).trans
      ((add_le_add hc' ht').trans (by linarith)))
    (fun i hi => (joint_collisions s hs' i hi).trans (hc'.trans (by linarith)))
  rw [H_words,H_msg] at h
  change H (words (d+m)) (read id) ≤ _ at h'
  rw [H_words,Law.H_id,H_draw] at h'
  exact ⟨M,h,h'⟩

end C3c.Lower.Mixed
