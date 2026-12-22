module

public import C3c.Classes.Residue

/-! The two block estimates and additivity for independent products. -/

@[expose] public section

noncomputable section
namespace C3c.Classes
open Real

variable {Ω G : Type} [Fintype Ω] [AddCommGroup G]
  (μ : Law Ω) (S T : Ω → G) {n : ℕ} (φ : G →+ Bits n)

lemma bits_entropy (X : Ω → Bits n) : μ.H X ≤ n := by
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  refine (μ.H_le_card X).trans (le_of_eq ?_)
  simp only [Bits, Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_ofNat,
    log₂, log_pow]
  field_simp

lemma left_defect [Fintype G] :
    (profile μ S T).J - μ.H T - μ.H (mask S T φ) ≤ μ.cond S (φ ∘ S) := by
  let W := mask S T φ
  have h := μ.cover (fun i => (T i,W i)) S (φ ∘ S) (fun i => (S i,T i))
    (by
      intro i j h
      obtain ⟨ht, hw⟩ := Prod.mk.inj h
      simp only [W, mask, map_sub, ht] at hw
      simpa [Function.comp_apply] using congrArg (· + φ (T j)) hw)
    (by intro i j h; simp [h])
    (by intro i j h e; rw [e,(Prod.mk.inj h).1])
  have e : μ.H (fun i => (S i,(φ ∘ S) i)) = μ.H S := by
    apply μ.equiv
    intro i j
    simp only [Prod.mk.injEq, Function.comp_apply]
    exact ⟨And.left,fun he => ⟨he,congrArg φ he⟩⟩
  unfold Law.cond
  rw [e]
  change μ.H (fun i => (S i,T i)) - μ.H T - μ.H W ≤ _
  linarith only [h, μ.subadd T W]

lemma product_binary [Fintype G] {k : ℝ} (hk : 0 ≤ k) (hn : (n : ℝ) ≤ k)
    (h : μ.cond S (φ ∘ S) ≤ k/20) :
    product.L (profile μ S T) ≤ (3-product.r)/3 * log₂ 3 * k := by
  have hs : μ.H S ≤ k + k/20 := by
    have hm : μ.H S ≤ μ.H (fun i => (S i,(φ ∘ S) i)) :=
      μ.mono fun _ _ he => (Prod.mk.inj he).1
    unfold Law.cond at h
    linarith only [h, hn, hm, bits_entropy μ (φ ∘ S)]
  have ht : 0 ≤ μ.H T := by
    have hm : μ.H T ≤ μ.H (fun i => (T i,T i)) := μ.mono fun _ _ he => (Prod.mk.inj he).1
    linarith only [hm,μ.subadd T T]
  have hp : μ.H (S+T) ≤ (profile μ S T).J := by
    apply μ.mono
    intro i j he
    simp only [Pi.add_apply, (Prod.mk.inj he).1, (Prod.mk.inj he).2]
  have hq : μ.H (mask S T φ) ≤ μ.H (S-T) := μ.mono fun _ _ he => congrArg φ he
  have hc := mul_le_mul_of_nonneg_right product_coefficient.le hk
  have h₁ := diagonal_bound μ S T φ
  have h₂ := katzTao μ S T
  have h₃ := (left_defect μ S T φ).trans h
  unfold Profile.Δ at h₂
  norm_num [Weights.L, product, row] at hc ⊢
  simp only [profile] at h₁ h₂ h₃ hp ⊢
  linarith only [hk, hs, ht, hp, hq, h₁, h₂, h₃, hc]

lemma product_block [Fintype G] {k : ℝ} (hk : 0 ≤ k) (h : Block μ S T k) :
    product.L (profile μ S T) ≤ (3-product.r)/3 * log₂ 3 * k := by
  rcases h with ⟨n, ψ, hn, hs⟩ | ⟨he,hd⟩
  · exact product_binary μ S T ψ hk hn hs
  have hkt := katzTao μ S T
  unfold Profile.Δ at hkt
  norm_num [Weights.L, product, row]
  linarith only [hkt,he,hd]

lemma split_L {B C : Type} [AddCommGroup B] [AddCommGroup C]
    (e : G ≃+ B × C)
    (hi : μ.indep (fun i => ((e (S i)).1, (e (T i)).1))
      (fun i => ((e (S i)).2, (e (T i)).2))) :
    product.L (profile μ S T) =
      product.L (profile μ (fun i => (e (S i)).1) (fun i => (e (T i)).1)) +
      product.L (profile μ (fun i => (e (S i)).2) (fun i => (e (T i)).2)) := by
  let X := fun i => ((e (S i)).1, (e (T i)).1)
  let Y := fun i => ((e (S i)).2, (e (T i)).2)
  have split (Z : Ω → G) (f : B × B → B) (g : C × C → C)
      (he : ∀ i, e (Z i) = (f (X i),g (Y i))) :
      μ.H Z = μ.H (f ∘ X) + μ.H (g ∘ Y) := by
    refine Eq.trans (μ.equiv ?_) (μ.independent_H hi f g)
    intro i j
    rw [← e.injective.eq_iff, he, he]
  have hs := split S Prod.fst Prod.fst (fun _ => rfl)
  have ht := split T Prod.snd Prod.snd (fun _ => rfl)
  have hp := split (S+T) (fun b => b.1+b.2) (fun c => c.1+c.2)
    (by intro i; rw [Pi.add_apply,map_add]; rfl)
  have hm := split (S-T) (fun b => b.1-b.2) (fun c => c.1-c.2)
    (by intro i; rw [Pi.sub_apply,map_sub]; rfl)
  have hd := split (fun i => S i - 2 • T i) (fun b => b.1 - 2 • b.2) (fun c => c.1 - 2 • c.2)
    (by intro i; rw [map_sub,map_nsmul]; rfl)
  have hj : μ.H (fun i => (S i,T i)) = μ.H X + μ.H Y := by
    refine Eq.trans (μ.equiv ?_) (μ.independent_H hi id id)
    intro i j
    simp only [id, Prod.mk.injEq]
    simp only [← e.injective.eq_iff]
    simp only [Prod.ext_iff]
    tauto
  simp only [Weights.L, profile, hs,ht,hp,hm,hd,hj, Function.comp_def, X, Y]
  ring!

lemma blocks_bound {k : ℝ} (h : Blocks μ S T k) :
    Finite G → product.L (profile μ S T) ≤ (3-product.r)/3 * log₂ 3 * k := by
  induction h with
  | @leaf A _ X Y k hk h =>
    intro hA
    let _ := Fintype.ofFinite A
    exact product_block μ X Y hk h
  | @split A B C _ _ _ X Y k l e hi _ _ ih₁ ih₂ =>
    intro hA
    have hB : Finite B := Finite.of_injective (fun b => e.symm (b,0))
      (fun _ _ he => (Prod.mk.inj (e.symm.injective he)).1)
    have hC : Finite C := Finite.of_injective (fun c => e.symm (0,c))
      (fun _ _ he => (Prod.mk.inj (e.symm.injective he)).2)
    rw [split_L μ X Y e hi, mul_add]
    exact add_le_add (ih₁ hB) (ih₂ hC)

lemma product_residue [Fintype G] {m : ℕ} (h : ProdClass μ S T m) :
    product.L (profile μ S T) ≤ (3-product.r)/3 * log₂ 3 * m := by
  obtain ⟨k,hk,h⟩ := h
  refine (blocks_bound μ S T h (by infer_instance)).trans ?_
  apply mul_le_mul_of_nonneg_left hk
  have h₁ : 0 ≤ (3-product.r)/3 := by norm_num [product,row]
  exact mul_nonneg h₁ (div_nonneg (log_nonneg (by norm_num)) (log_nonneg (by norm_num)))

end C3c.Classes
