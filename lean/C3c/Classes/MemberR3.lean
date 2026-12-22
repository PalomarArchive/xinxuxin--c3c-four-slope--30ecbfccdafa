module

public import C3c.Classes.R3Lower

/-! Proposition 8.1, membership of the mixed-modulus construction. -/
@[expose] public section
namespace C3c.Classes
open R3 Filter C3c.Lower

/-- Proposition 8.1 for every choice of matrices satisfying the two
decoding estimates of §7, along the full admissible progression. -/
theorem proposition_8_1 (B : ∀ k, Data (N k))
    (h : ∀ᶠ k in atTop, UniformType (B k).μ ∧ (B k).Decoding) :
    (∀ᶠ k in atTop, (B k).Conditions (L k) ∧
      let P := (B k).lifted (L k)
      2 * P.M > P.J ∧ P.D > P.M) ∧
    liminf (fun k => ((B k).lifted (L k)).rate) atTop ≥ star ∧ star > c₁ := by
  apply transfer B (fun k => loss 4 (N k)) (fun k => loss 8 (N k))
    (loss_limit 4) (loss_limit 8)
  filter_upwards [h] with k hk
  obtain ⟨ht,hd,hj⟩ := hk
  exact ⟨ht.source, by simpa only [loss, ← sub_sub] using hd,
    by simpa only [loss, ← sub_sub] using hj⟩

/-- The Lean variant of Theorem 1.1 uses independent words and systematic
matrices. The selection and all the rate assertions here are unconditional. -/
theorem proposition_8_1_lower :
    ∃ B : ∀ k, Data (N k),
      (∀ᶠ k in atTop, Systematic (B k) ∧ (B k).Conditions (L k) ∧
        let P := (B k).lifted (L k)
        2 * P.M > P.J ∧ P.D > P.M) ∧
      liminf (fun k => ((B k).lifted (L k)).rate) atTop ≥ star ∧ star > c₁ := by
  obtain ⟨B,h⟩ := systematic_family
  obtain ⟨he,hr⟩ := transfer B (fun k => penalty (N k)) (fun k => penalty (N k))
    penalty_limit penalty_limit (h.mono fun _ hk => hk.2)
  refine ⟨B,?_,hr⟩
  filter_upwards [h,he] with k hk he'
  exact ⟨hk.1,he'⟩

end C3c.Classes
