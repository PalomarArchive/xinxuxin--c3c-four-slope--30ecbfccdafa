module

public import C3c.Lower.Fano
public import C3c.Lower.Projection
public import C3c.Lower.Typical

@[expose] public section
/-! Finite union bounds and deterministic simultaneous decoding. -/
noncomputable section
namespace C3c.Lower.Proj
open Finset
open scoped Classical

variable {α β γ δ Λ : Type*}

theorem event_or (μ : Law Λ) (P Q : Λ → Prop) :
    event μ (fun i => P i ∨ Q i) ≤ event μ P + event μ Q := by
  unfold event
  rw [← Law.avg_add]
  apply Law.avg_mono
  intro i _
  by_cases h : P i <;> by_cases h' : Q i <;> simp [h,h']

theorem union_bound (μ : Law Λ) (s : Finset α) (P : α → Λ → Prop)
    {q : ℝ} (h : ∀ a ∈ s, event μ (P a) ≤ q) :
    event μ (fun l => ∃ a ∈ s, P a l) ≤ s.card*q := by
  refine le_trans ?_ (Hash.avg_hits μ s (fun l a => P a l) h)
  apply Law.avg_mono
  intro l _
  split
  · next he =>
    obtain ⟨a,ha,hp⟩ := he
    have hle := single_le_sum (s := s) (f := fun a => if P a l then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) ha
    rw [ite_eq_left hp] at hle
    exact hle
  · exact Hash.hits_nonneg _ _ _

/-- Count distinct competing labels, even when the typical set contains
many sample points realizing the same competitor. -/
theorem union_labels [DecidableEq β] (μ : Law Λ) (s : Finset α) (f : α → β)
    (P : α → Λ → Prop) {q : ℝ} (h : ∀ a ∈ s, event μ (P a) ≤ q)
    (he : ∀ a ∈ s, ∀ b ∈ s, f a = f b → ∀ l, P a l → P b l) :
    event μ (fun l => ∃ a ∈ s, P a l) ≤ (s.image f).card*q := by
  let Q := fun y l => ∃ a ∈ s, f a = y ∧ P a l
  refine le_trans (event_mono μ (Q := fun l => ∃ y ∈ s.image f, Q y l) ?_)
    (union_bound μ (s.image f) Q ?_)
  · rintro l ⟨a,ha,hp⟩
    exact ⟨f a,mem_image_of_mem f ha,a,ha,rfl,hp⟩
  · intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    refine le_trans (event_mono μ ?_) (h _ hb)
    rintro l ⟨a,ha,e,hp⟩
    exact he _ ha _ hb e l hp

def conflict (s : Finset α) (X : α → β) (Y : Λ → α → δ) (i : α) (l : Λ) :=
  ∃ j ∈ s, X j ≠ X i ∧ Y l j = Y l i

def decoder (s : Finset α) (X : α → β) (Y : α → δ) (i : α) (y : δ) : β :=
  if h : ∃ a ∈ s, Y a = y then X h.choose else X i

theorem decode_bound (μ : Law α) (ν : Law Λ) (s : Finset α) (hs : s ⊆ μ.support)
    (X : α → β) (Y : Λ → α → δ) (i₀ : α) {η : ℝ}
    (h : ∀ i ∈ s, event ν (conflict s X Y i) ≤ η) (hp : 0 ≤ η) :
    ν.avg (fun l => error μ X (Y l) (decoder s X (Y l) i₀)) ≤ 1 - μ.weight s + η := by
  let loss := fun i l => if X i = decoder s X (Y l) i₀ (Y l i) then (0:ℝ) else 1
  have he : ν.avg (fun l => error μ X (Y l) (decoder s X (Y l) i₀)) =
      μ.avg (fun i => ν.avg (loss i)) := by
    simp only [error, Law.avg, loss, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun l _ => mul_left_comm _ _ _
  rw [he]
  refine le_trans (b := μ.avg (fun i => 1 - (if i ∈ s then 1 else 0) + η)) ?_
    (by rw [μ.avg_add,μ.avg_sub,μ.avg_const,μ.avg_const,μ.weight_eq s hs])
  apply μ.avg_mono
  intro i _
  by_cases hi : i ∈ s
  · simp only [hi,↓reduceIte,sub_self,zero_add]
    refine le_trans (ν.avg_mono ?_) (h i hi)
    intro l _
    have hy : ∃ a ∈ s, Y l a = Y l i := ⟨i,hi,rfl⟩
    unfold loss decoder
    rw [dite_eq_left hy]
    split
    · split <;> norm_num
    · next hne =>
      have hc : conflict s X Y i l :=
        ⟨hy.choose,hy.choose_spec.1,Ne.symm hne,hy.choose_spec.2⟩
      rw [ite_eq_left hc]
  · simp only [hi,↓reduceIte,sub_zero]
    refine le_trans (b := ν.avg (fun _ => 1)) (ν.avg_mono ?_) ?_
    · intro l _; unfold loss; split <;> norm_num
    · rw [Law.avg_const]; linarith

theorem select_two (ν : Law Λ) (f g : Λ → ℝ) {b : ℝ}
    (hf : ν.avg f ≤ b) (hg : ν.avg g ≤ b)
    (hf' : ∀ l, 0 ≤ f l) (hg' : ∀ l, 0 ≤ g l) :
    ∃ l, f l ≤ 2*b ∧ g l ≤ 2*b := by
  obtain ⟨l,_,h⟩ := Hash.choose_seed ν (fun l => -1*(f l+g l))
  rw [Law.avg_mul,Law.avg_add] at h
  exact ⟨l,by linarith [hg' l],by linarith [hf' l]⟩

theorem error_nonneg (μ : Law α) (X : α → β) (Y : α → δ) (d : δ → β) :
    0 ≤ error μ X Y d := by
  refine le_trans (μ.avg_const 0).ge (μ.avg_mono ?_)
  intro i _
  split <;> norm_num

theorem decoding {β' δ' : Type*} (μ : Law α) (ν : Law Λ)
    (s : Finset α) (hs : s ⊆ μ.support)
    (X : α → β) (Y : Λ → α → δ) (X' : α → β') (Y' : Λ → α → δ')
    {η B : ℝ} (hp : 0 ≤ η) (hb : 0 ≤ B) (hw : 1-η ≤ μ.weight s)
    (hc : (μ.support.card:ℝ) ≤ 2^B)
    (h : ∀ i ∈ s, event ν (conflict s X Y i) ≤ η)
    (h' : ∀ i ∈ s, event ν (conflict s X' Y' i) ≤ η) :
    ∃ l, H μ X ≤ H μ (Y l) + 1 + 4*η*B ∧
         H μ X' ≤ H μ (Y' l) + 1 + 4*η*B := by
  obtain ⟨a,_⟩ := μ.nonempty
  obtain ⟨l,h₁,h₂⟩ := select_two ν _ _ (decode_bound μ ν s hs X Y a h hp)
    (decode_bound μ ν s hs X' Y' a h' hp) (fun _ => error_nonneg _ _ _ _)
    (fun _ => error_nonneg _ _ _ _)
  refine ⟨l,?_,?_⟩
  · have hc' : ((μ.support.image X).card : ℝ) ≤ 2^B :=
      (Nat.cast_le.mpr card_image_le).trans hc
    exact (fano μ X (Y l) (decoder s X (Y l) a) hc').trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (h₁.trans (by linarith)) hb) _)
  · have hc' : ((μ.support.image X').card : ℝ) ≤ 2^B :=
      (Nat.cast_le.mpr card_image_le).trans hc
    exact (fano μ X' (Y' l) (decoder s X' (Y' l) a) hc').trans
      (add_le_add_right (mul_le_mul_of_nonneg_right (h₂.trans (by linarith)) hb) _)

end C3c.Lower.Proj
