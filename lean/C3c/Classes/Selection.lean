module

public import C3c.Classes.Rates

/-! Passing from the original cell counts to a uniform retained subset.
Use the actual normalized hash length for the first count and its limit
for the other two, as in the type-class argument. -/

@[expose] public section

noncomputable section
namespace C3c.Classes
open Filter Topology
open scoped Classical

namespace Cell
variable (c : Cell) (Y : Fin c.N → ℕ)

def originalFibre (i : Fin c.N) := (Finset.univ.filter fun j => Y j = Y i).card

def originalBad (a : ℝ) :=
  Finset.univ.filter (fun i => a < log₂ (c.originalFibre Y i) / c.n)

lemma bad_subset (e : Fin c.q ↪ Fin c.N) (he : ∀ i, c.X i = Y (e i)) (a : ℝ) :
    (c.bad a).card ≤ (c.originalBad Y a).card := by
  apply Finset.card_le_card_of_injOn e _ e.injective.injOn
  intro i hi
  have hf : c.fibre i ≤ c.originalFibre Y (e i) := by
    apply Finset.card_le_card_of_injOn e _ e.injective.injOn
    intro j hj
    simp only [Finset.mem_coe,Finset.mem_filter,Finset.mem_univ,true_and] at hj ⊢
    rw [← he, ← he, hj]
  simp only [bad, originalBad, Finset.mem_coe, Finset.mem_filter,Finset.mem_univ,true_and] at hi ⊢
  exact hi.trans_le (div_le_div_of_nonneg_right
    (log₂_mono (by exact_mod_cast c.fibre_pos i) (by exact_mod_cast hf)) (by positivity))

def OriginalCounts (P : Profile) (b length η : ℝ) :=
  P.J - 2*length - η ≤ log₂ c.N / c.n ∧
  log₂ c.targets / c.n ≤ max (P.D-b) 0 + η ∧
  (let E := c.originalBad Y (max (P.J-P.M-b) 0 + η)
   0 < E.card → log₂ E.card / c.n ≤ log₂ c.N / c.n - η/4)

lemma retained (e : Fin c.q ↪ Fin c.N) (he : ∀ i, c.X i = Y (e i))
    {P : Profile} {b length η : ℝ} (h₁ : c.OriginalCounts Y P b length (η/2))
    (h₂ : c.OriginalCounts Y P b length η)
    (hl : length ≤ b + η/4) (hq : log₂ c.N / c.n - c.R ≤ η/8) :
    c.Counts P b η := by
  refine ⟨by linarith only [h₁.1,hl],h₂.2.1,?_,by linarith only [hq]⟩
  intro E h
  have hs := c.bad_subset Y e he (max (P.J-P.M-b) 0 + η)
  refine le_trans ?_ (h₂.2.2 (lt_of_lt_of_le h hs))
  exact div_le_div_of_nonneg_right
    (log₂_mono (by exact_mod_cast h) (by exact_mod_cast hs)) (by positivity)

end Cell

lemma TypeRate.of_counts {P : Profile} {r b δ : ℝ} (c : ℕ → Cell)
    (Y : ∀ i, Fin (c i).N → ℕ) (e : ∀ i, Fin (c i).q ↪ Fin (c i).N)
    (he : ∀ i j, (c i).X j = Y i (e i j)) (length : ℕ → ℝ) (hb : 0 ≤ b)
    (hl : Tendsto length atTop (𝓝 b)) (hδ : 0 < δ)
    (hn : Tendsto (fun i => ((c i).n : ℝ)) atTop atTop)
    (hm : ∀ᶠ i in atTop, (c i).uniform.H (c i).X ≤ (c i).M ∧ δ ≤ (c i).test)
    (hc : ∀ η : ℝ, 0 < η → ∀ᶠ i in atTop, (c i).OriginalCounts (Y i) P b (length i) η)
    (hq : Tendsto (fun i => log₂ (c i).N / (c i).n - (c i).R) atTop (𝓝 0))
    (hr : Tendsto (fun i => (c i).out / (c i).test) atTop (𝓝 r)) : TypeRate P r := by
  refine ⟨c,b,δ,hb,hδ,hn,hm,?_,hr⟩
  intro η hη
  filter_upwards [hc (η/2) (by positivity),hc η hη,
    hl.eventually (ge_mem_nhds (show b < b+η/4 by linarith)),
    hq.eventually (ge_mem_nhds (show 0 < η/8 by positivity))] with i h₁ h₂ h₃ h₄
  exact (c i).retained (Y i) (e i) (he i) h₁ h₂ h₃ h₄

end C3c.Classes
