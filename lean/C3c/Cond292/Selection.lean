module

public import C3c.Cond292.Average

@[expose] public section

/-! Finite common-hash selection. Delete edges with high collision counts
before choosing the two labels. A first moment suffices, since the chosen
slice can be trimmed to exactly the prescribed cardinality. -/
noncomputable section
open Finset Real
open scoped Classical
namespace Cond292.Hash

variable {Ω I A B G : Type} [Fintype Ω] [Fintype I] [Fintype B] [Nonempty B]

def fiber (f : I → G) (i : I) := univ.filter fun j => f j = f i

structure Selected (D : I → G) (U : Fin 4 → I → G) (t : Fin 4)
    (n : ℕ) (K V : ℝ) (s : Finset I) : Prop where
  size : s.card = n
  inj : Set.InjOn D s
  upper : ∀ r, ((s.image (U r)).card:ℝ) ≤ V + 1
  lower : ∀ i ∈ s, ((s.filter fun j => U t j = U t i).card:ℝ) ≤ K + 1

omit [Fintype I] in
lemma sparse.mono {μ : Law Ω} {f : Ω → I → A} {s s' : Finset I} {p : ℝ}
    (h : sparse μ f s p) (hs : s' ⊆ s) : sparse μ f s' p :=
  fun i hi j hj => h i (hs hi) j (hs hj)

omit [Fintype I] [Fintype B] [Nonempty B] in
lemma isolated {s : Finset I} {f : I → B} {i j : I}
    (h : ((others s f i).card:ℝ) < 1) (hj : j ∈ s) (he : f j = f i) : j = i := by
  by_contra hn
  have hp := card_pos.mpr (show (others s f i).Nonempty from
    ⟨j, mem_filter.mpr ⟨hj, hn, he⟩⟩)
  exact h.not_ge (by exact_mod_cast hp)

lemma score_small {x y z k v : ℝ} (hk : 0 < k) (hv : 0 < v)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : x + k⁻¹*y + v⁻¹*z < 1) : x < 1 ∧ y < k ∧ z < v := by
  have h₁ : 0 ≤ k⁻¹*y := by positivity
  have h₂ : 0 ≤ v⁻¹*z := by positivity
  exact ⟨by linarith, (inv_mul_lt_iff₀ hk).mp (show k⁻¹*y < 1 by linarith) |>.trans_le (by simp),
    (inv_mul_lt_iff₀ hv).mp (show v⁻¹*z < 1 by linarith) |>.trans_le (by simp)⟩

/-- C10. Select a single realization with simultaneous size, injectivity and fiber bounds. -/
theorem select (μ : Law Ω) (D : I → G) (U : Fin 4 → I → G) (t : Fin 4)
    (tag : Ω → I → B) (label : Ω → G → A)
    (compatible : ∀ h i j, tag h i = tag h j → ∀ r, label h (U r i) = label h (U r j))
    {p K V : ℝ} (hp : 0 ≤ p) (hk : 0 < K) (hv : 0 < V)
    (ht : sparse μ tag univ p) (hl : ∀ r, sparse μ label (univ.image (U r)) p)
    (hD : ∀ i, (fiber D i).card * p ≤ 1/8)
    (hU : ∀ i, (fiber (U t) i).card * p ≤ K/16)
    (hV : ∀ r, (univ.image (U r)).card * p ≤ V/16)
    (n : ℕ) (hn : 2 * n * Fintype.card B ≤ Fintype.card I) (hn' : 0 < n) :
    ∃ h b s, (∀ i ∈ s, tag h i = b) ∧ Selected D U t n K V s := by
  let x (i : I) (h : Ω) : ℝ := (others (fiber D i) (tag h) i).card
  let y (i : I) (h : Ω) : ℝ := (others (fiber (U t) i) (tag h) i).card
  let z (i : I) (r : Fin 4) (h : Ω) : ℝ :=
    (others (univ.image (U r)) (label h) (U r i)).card
  let score (i : I) (h : Ω) := x i h + K⁻¹*y i h + V⁻¹*(∑ r, z i r h)
  have hpos (i : I) (h : Ω) : 0 ≤ score i h := by
    unfold score x y z
    positivity
  have he (i : I) : μ.E (score i) ≤ 1/2 := by
    have hx : μ.E (x i) ≤ 1/8 :=
      (others_bound μ tag _ p hp (ht.mono (subset_univ (fiber D i))) i
        (by simp [fiber])).trans (hD i)
    have hy : μ.E (y i) ≤ K/16 :=
      (others_bound μ tag _ p hp (ht.mono (subset_univ (fiber (U t) i))) i
        (by simp [fiber])).trans (hU i)
    have hz (r) : μ.E (z i r) ≤ V/16 :=
      (others_bound μ label _ p hp (hl r) (U r i) (mem_image_of_mem _ (mem_univ i))).trans (hV r)
    have hz' : (∑ r, μ.E (z i r)) ≤ 4*(V/16) := by
      simpa using (sum_le_sum (s := univ) fun r _ => hz r)
    unfold score
    rw [Law.E_add, Law.E_add, Law.E_mul, Law.E_mul, μ.E_sum]
    have hy' : K⁻¹ * μ.E (y i) ≤ 1/16 := (inv_mul_le_iff₀ hk).mpr (by linarith)
    have hz'' : V⁻¹ * (∑ r, μ.E (z i r)) ≤ 1/4 := (inv_mul_le_iff₀ hv).mpr (by linarith)
    linarith
  obtain ⟨h,b,s,hs,hg⟩ := choose_slice μ tag score hpos he n hn
  have hb (i) (hi : i ∈ s) : x i h < 1 ∧ y i h < K ∧ (∑ r, z i r h) < V := by
    apply score_small hk hv _ _ _ (hg i hi).2
    · unfold x; positivity
    · unfold y; positivity
    · unfold z; positivity
  have eq (i j) (hi : i ∈ s) (hj : j ∈ s) : tag h j = tag h i :=
    (hg j hj).1.trans (hg i hi).1.symm
  refine ⟨h,b,s,fun i hi => (hg i hi).1,hs,?_,?_,?_⟩
  · intro i hi j hj heq
    exact isolated (hb j hj).1 (mem_filter.mpr ⟨mem_univ i, heq⟩) (eq j i hj hi)
  · intro r
    obtain ⟨i, hi⟩ := card_pos.mp (hs.symm ▸ hn' : 0 < s.card)
    have hzr : z i r h < V := (single_le_sum (f := fun r => z i r h)
      (fun r _ => by unfold z; positivity) (mem_univ r)).trans_lt (hb i hi).2.2
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (small_bucket _ _ _ V hzr)
    intro a ha
    obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ j), compatible h j i (eq i j hi hj) r⟩
  · intro i hi
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (small_bucket _ _ _ K (hb i hi).2.1)
    intro j hj
    obtain ⟨hj, hu⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ j, hu⟩, eq i j hi hj⟩

end Cond292.Hash
