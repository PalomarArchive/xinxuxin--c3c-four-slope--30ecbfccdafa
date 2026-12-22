module

public import C3c.Lower.Independent

@[expose] public section

/-!
L-Hash by two finite averages. First pick a map with many edges which are
neither crowded nor colliding. Then pigeonhole the pair of labels. This
removes the two random labels from the probability space.
-/

noncomputable section
namespace C3c.Lower.Hash
open Finset
open scoped Classical
variable {α β δ κ Λ τ : Type*}

theorem avg_sum_finset (μ : Law Λ) (s : Finset α) (f : Λ → α → ℝ) :
    μ.avg (fun l => ∑ a ∈ s, f l a) = ∑ a ∈ s, μ.avg (fun l => f l a) := by
  simp only [Law.avg,mul_sum]
  rw [sum_comm]

theorem choose_seed (μ : Law Λ) (f : Λ → ℝ) :
    ∃ l ∈ μ.support, μ.avg f ≤ f l := by
  by_contra! h
  have he := sum_lt_sum_of_nonempty μ.nonempty
    (fun i hi => mul_lt_mul_of_pos_left (h i hi) (μ.positive i hi))
  exact he.ne (μ.avg_const (μ.avg f)).symm

theorem choose_cell [Fintype κ] [Nonempty κ] [DecidableEq κ] (s : Finset α) (g : α → κ) :
    ∃ z : κ, (s.card : ℝ) ≤ Fintype.card κ * ((s.filter fun x => g x = z).card : ℝ) := by
  obtain ⟨z,_,hz⟩ := Finset.exists_max_image (univ : Finset κ)
    (fun z => (s.filter fun i => g i = z).card) univ_nonempty
  refine ⟨z,?_⟩
  have h := sum_le_sum (s := univ) hz
  rw [sum_const, card_univ, smul_eq_mul] at h
  have he := sum_fiberwise_of_maps_to (s := s) (g := g)
    (fun i _ => mem_univ (g i)) (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at he
  rw [he] at h
  exact_mod_cast h

def hits (s : Finset α) (P : Λ → α → Prop) (l : Λ) :=
  ∑ i ∈ s, if P l i then (1 : ℝ) else 0

theorem avg_hits (μ : Law Λ) (s : Finset α) (P : Λ → α → Prop) {q : ℝ}
    (h : ∀ i ∈ s, μ.avg (fun l => if P l i then 1 else 0) ≤ q) :
    μ.avg (hits s P) ≤ s.card*q := by
  unfold hits
  rw [avg_sum_finset μ s (fun l i => if P l i then 1 else 0)]
  simpa only [sum_const, nsmul_eq_mul] using sum_le_sum h

theorem crowd [DecidableEq κ] (μ : Law Λ) (s : Finset β) (h : Λ → β → κ) (y : β)
    {q : ℝ} (hq : 0 ≤ q)
    (hh : ∀ z ∈ s, z ≠ y → μ.avg (fun l => if h l z = h l y then 1 else 0) ≤ q) :
    μ.avg (hits s (fun l z => h l z = h l y)) ≤ 1 + s.card*q := by
  unfold hits
  rw [avg_sum_finset μ s (fun l z => @ite ℝ (h l z = h l y) (Classical.propDecidable _) 1 0)]
  calc
    _ ≤ ∑ z ∈ s, ((if z = y then (1:ℝ) else 0) + q) := by
      refine sum_le_sum fun z hz => ?_
      by_cases hy : z = y
      · subst z; simp [Law.avg_const,hq]
      · simp only [hy, ↓reduceIte, zero_add]
        refine le_trans (μ.avg_mono ?_) (hh z hz hy)
        intro l _
        by_cases e : h l z = h l y <;> simp [e]
    _ ≤ _ := by
      rw [sum_add_distrib,sum_ite_eq',sum_const,nsmul_eq_mul]
      split <;> linarith

variable [Fintype τ]

/-- The union bound is applied pointwise. Each competitor costs one and
each test costs its crowd size divided by the common cap. -/
theorem good_edges (μ : Law Λ) (s : Finset α) (bad : α → Λ → ℝ)
    (cost : τ → α → Λ → ℝ) {B : ℝ} (hb : 0 < B)
    (hbad : ∀ a ∈ s, μ.avg (bad a) ≤ 1/4)
    (hc : ∀ t a, a ∈ s → μ.avg (cost t a) ≤ B/16)
    (h₄ : Fintype.card τ = 4)
    (hn : ∀ a l, 0 ≤ bad a l) (hn' : ∀ t a l, 0 ≤ cost t a l) :
    ∃ l ∈ μ.support, ∃ G ⊆ s, (s.card : ℝ)/2 ≤ G.card ∧
      ∀ a ∈ G, bad a l < 1 ∧ ∀ t, cost t a l ≤ B := by
  let ok := fun a l => bad a l < 1 ∧ ∀ t, cost t a l ≤ B
  let keep := fun l a => if ok a l then (1:ℝ) else 0
  have he (a) (ha : a ∈ s) : (1:ℝ)/2 ≤ μ.avg (fun l => keep l a) := by
    have hm : μ.avg (fun _ => (1:ℝ)) ≤
        μ.avg (fun l => keep l a + bad a l + (1/B)*∑ t, cost t a l) := by
      apply μ.avg_mono
      intro l _
      have h₀ := hn a l
      have h₁ : 0 ≤ (1/B)*∑ t, cost t a l :=
        mul_nonneg (by positivity) (sum_nonneg fun t _ => hn' t a l)
      unfold keep
      split
      · linarith
      · next h =>
        unfold ok at h
        by_cases h' : bad a l < 1
        · obtain ⟨t,ht⟩ := not_forall.mp (fun h'' => h ⟨h',h''⟩)
          have hsum : B ≤ ∑ t, cost t a l :=
            (le_of_not_ge ht).trans (single_le_sum (fun t _ => hn' t a l) (mem_univ t))
          have h₂ := mul_le_mul_of_nonneg_left hsum (by positivity : (0:ℝ) ≤ 1/B)
          rw [one_div, inv_mul_cancel₀ hb.ne'] at h₂
          rw [one_div]
          linarith
        · linarith
    rw [μ.avg_const, μ.avg_add, μ.avg_add, μ.avg_mul, μ.avg_sum (fun t l => cost t a l)] at hm
    have ht := sum_le_sum (s := univ) (fun t _ => hc t a ha)
    rw [sum_const,card_univ,h₄,nsmul_eq_mul] at ht
    have hu := mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 1/B)
    rw [show 1/B*((↑(4:ℕ):ℝ)*(B/16)) = 1/4 by push_cast; field_simp; ring] at hu
    linarith [hbad a ha]
  obtain ⟨l,hl,h⟩ := choose_seed μ (fun l => ∑ a ∈ s, keep l a)
  rw [avg_sum_finset μ s keep] at h
  have hh := (sum_le_sum he).trans h
  unfold keep at hh
  rw [← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hh
  refine ⟨l, hl, s.filter (fun a => ok a l), filter_subset _ _, ?_, fun _ ha => (mem_filter.mp ha).2⟩
  linarith

theorem hits_card (s : Finset α) (P : Λ → α → Prop) (l : Λ) [DecidablePred (P l)] :
    hits s P l = ((s.filter (P l)).card:ℝ) := by
  have h : ((s.filter (P l)).card:ℝ) = ∑ _ ∈ s.filter (P l), (1:ℝ) := by simp
  rw [h, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases hp : P l i <;> simp [hp]

theorem hits_nonneg (s : Finset α) (P : Λ → α → Prop) (l : Λ) : 0 ≤ hits s P l := by
  apply sum_nonneg
  intro i _
  split <;> norm_num

/-- An abstract finite hash lemma with cap parameter 16. For a common linear
hash, agreement of the two labels implies agreement on each of the four
tests. On each target fiber the second test separates distinct inputs. -/
theorem restrict [DecidableEq κ] [DecidableEq β] [DecidableEq δ] [Fintype κ] [Nonempty κ] (μ : Law Λ) (s : Finset α)
    (D : α → δ) (F : τ → α → β) (tag : Λ → α → κ × κ) (h : Λ → β → κ)
    (h₄ : Fintype.card τ = 4)
    (hlin : ∀ l t i j, tag l i = tag l j → h l (F t i) = h l (F t j))
    (hsep : ∀ i j, D j = D i → j ≠ i → ∃ t, F t j ≠ F t i)
    (hpair : ∀ t, ∀ x ∈ s.image (F t), ∀ y ∈ s.image (F t), x ≠ y →
      μ.avg (fun l => if h l x = h l y then 1 else 0) ≤ 1 / Fintype.card κ)
    {M : ℝ} (hm : 0 ≤ M) (hs : ∀ t, ((s.image (F t)).card:ℝ) ≤ M)
    (hf : ∀ d, ((s.filter fun a => D a = d).card:ℝ) ≤ Fintype.card κ / 4) :
    ∃ G ⊆ s, Set.InjOn D ↑G ∧ (s.card:ℝ) ≤ 2 * (Fintype.card κ:ℝ)^2 * G.card ∧
      ∀ t, ((G.image (F t)).card:ℝ) ≤ 16*(1+M/Fintype.card κ) := by
  let K : ℝ := Fintype.card κ
  have hK : 0 < K := by unfold K; positivity
  let competitors := fun i => s.filter fun j => D j = D i ∧ j ≠ i
  let bad := fun i => hits (competitors i) (fun l j => tag l j = tag l i)
  let cost := fun t i => hits (s.image (F t)) (fun l y => h l y = h l (F t i))
  have hb (i) (hi : i ∈ s) : μ.avg (bad i) ≤ 1/4 := by
    refine (avg_hits μ (competitors i) (fun l j => tag l j = tag l i)
      (q := 1/K) (fun j hj => ?_)).trans ?_
    · obtain ⟨hj,h₁,h₂⟩ := mem_filter.mp hj
      obtain ⟨t,ht⟩ := hsep i j h₁ h₂
      refine le_trans (μ.avg_mono ?_) (hpair t _ (mem_image_of_mem _ hj)
        _ (mem_image_of_mem _ hi) ht)
      intro l _
      split
      · next e => rw [ite_eq_left (hlin l t j i e)]
      · split <;> norm_num
    · have hsub : competitors i ⊆ s.filter (fun j => D j = D i) :=
        fun j hj => mem_filter.mpr ⟨(mem_filter.mp hj).1, (mem_filter.mp hj).2.1⟩
      have he : ((competitors i).card : ℝ) ≤ K/4 :=
        (Nat.cast_le.mpr (card_le_card hsub)).trans (hf _)
      rw [one_div, ← div_eq_mul_inv, div_le_iff₀ hK]
      linarith
  have hc (t i) (hi : i ∈ s) : μ.avg (cost t i) ≤ 16*(1+M/K)/16 := by
    have h₁ := crowd μ (s.image (F t)) h (F t i) (q := 1/K) (by positivity)
      (fun z hz => hpair t z hz _ (mem_image_of_mem _ hi))
    refine h₁.trans ?_
    rw [one_div, ← div_eq_mul_inv]
    linarith [div_le_div_of_nonneg_right (hs t) hK.le]
  obtain ⟨l,_,G,hG,hg,good⟩ := good_edges μ s bad cost (by positivity : 0 < 16*(1+M/K))
    hb hc h₄ (fun _ => hits_nonneg _ _) (fun _ _ => hits_nonneg _ _)
  obtain ⟨z,hz⟩ := choose_cell G (tag l)
  let T := G.filter fun a => tag l a = z
  have hT : T ⊆ G := filter_subset _ _
  refine ⟨T,hT.trans hG,?_,?_,?_⟩
  · intro i hi j hj e
    by_contra hne
    have ht : tag l j = tag l i :=
      (mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm
    have hj' : j ∈ competitors i := mem_filter.mpr ⟨hG (hT hj),e.symm,Ne.symm hne⟩
    have hle : 1 ≤ bad i l := by
      have hh := single_le_sum (s := competitors i)
        (f := fun a => @ite ℝ (tag l a = tag l i) (Classical.propDecidable _) 1 0)
        (fun _ _ => by split <;> norm_num) hj'
      rw [ite_eq_left ht] at hh
      exact hh
    exact (good i (hT hi)).1.not_ge hle
  · rw [Fintype.card_prod,Nat.cast_mul] at hz
    change (G.card:ℝ) ≤ _ * (T.card:ℝ) at hz
    linarith
  · intro t
    rcases T.eq_empty_or_nonempty with he | ⟨i,hi⟩
    · rw [he,image_empty,card_empty,Nat.cast_zero]; positivity
    have hsub : T.image (F t) ⊆ (s.image (F t)).filter
        (fun y => h l y = h l (F t i)) := by
      intro y hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      exact mem_filter.mpr ⟨mem_image_of_mem _ (hG (hT hj)),hlin _ _ _ _
        ((mem_filter.mp hj).2.trans (mem_filter.mp hi).2.symm)⟩
    have hle := (good i (hT hi)).2 t
    unfold cost at hle
    rw [hits_card] at hle
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans hle

end C3c.Lower.Hash
