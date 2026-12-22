module

public import C3c.Lower.LinearHash
public import C3c.Lower.NoisePair
public import C3c.Lower.Typical
public import C3c.Lower.Encoding
public import Mathlib.Tactic.DeriveFintype

@[expose] public section
/-! Block amplification in the integer (S,T) coordinates. -/
noncomputable section
namespace C3c.Lower

deriving instance Fintype for Noise.Test

namespace Amp
open Noise Hash Finset
open scoped Classical

abbrev Letter := ℤ × ℤ
abbrev Block (n : ℕ) := Fin n → Letter

def D (p : Letter) := p.1 - 2*p.2
def read {α β : Type*} {n : ℕ} (f : α → β) (p : Fin n → α) := fun i => f (p i)
def hashTag {n p : ℕ} [Fact p.Prime] (l : Fin n → ZMod p) (i : Block n) :=
  (hash l (read Prod.fst i),hash l (read Prod.snd i))

variable {n p : ℕ}

theorem hash_consistent [Fact p.Prime] (l : Fin n → ZMod p) (F : Test) (i j : Block n)
    (e : hashTag l i = hashTag l j) :
    hash l (read F.apply i) = hash l (read F.apply j) := by
  obtain ⟨hs,ht⟩ := Prod.mk.inj e
  cases F
  · exact hs
  · exact ht
  · change hash l (read Prod.fst i + read Prod.snd i) =
      hash l (read Prod.fst j + read Prod.snd j)
    rw [hash_add,hash_add,hs,ht]
  · change hash l (read Prod.fst i - read Prod.snd i) =
      hash l (read Prod.fst j - read Prod.snd j)
    rw [hash_sub,hash_sub,hs,ht]

theorem target_separates (i j : Block n) (e : read D i = read D j) (hne : i ≠ j) :
    read Prod.snd i ≠ read Prod.snd j := by
  intro h
  apply hne
  funext k
  have h₁ := congrFun h k
  have h₂ := congrFun e k
  simp only [read,D] at h₁ h₂
  exact Prod.ext (by omega) h₁

def width (μ : Law Letter) : ℕ :=
  Finset.univ.sup fun F : Test => (μ.support ×ˢ μ.support).sup fun q =>
    (F.apply q.1 - F.apply q.2).natAbs

set_option maxHeartbeats 600000 in
theorem restrict_block [Fact p.Prime] (μ : Law Letter) (hp : width μ < p)
    (s : Finset (Block n)) (hs : s ⊆ (μ.iid (Fin n)).support)
    {M : ℝ} (hm : 0 ≤ M) (hF : ∀ F : Test, ((s.image (read F.apply)).card:ℝ) ≤ M)
    (hf : ∀ d, ((s.filter fun i => read D i = d).card:ℝ) ≤ (p:ℝ)/4) :
    ∃ G ⊆ s, Set.InjOn (read D) (G : Set (Block n)) ∧
      (s.card:ℝ) ≤ 2*(p:ℝ)^2*G.card ∧
      ∀ F : Test, ((G.image (read F.apply)).card:ℝ) ≤ 16*(1+M/p) := by
  have hb (F : Test) (i) (hi : i ∈ s) (j) (hj : j ∈ s) (k : Fin n) :
      (read F.apply i k - read F.apply j k).natAbs < p := by
    have h : (i k,j k) ∈ μ.support ×ˢ μ.support := Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp (hs hi) k,
      Fintype.mem_piFinset.mp (hs hj) k⟩
    exact lt_of_le_of_lt ((le_sup (f := fun q : Letter × Letter =>
      (F.apply q.1 - F.apply q.2).natAbs) h).trans
      (le_sup (f := fun F : Test => (μ.support ×ˢ μ.support).sup
        (fun q => (F.apply q.1 - F.apply q.2).natAbs)) (mem_univ F))) hp
  have hP (F : Test) (x) (hx : x ∈ s.image (read F.apply)) (y)
      (hy : y ∈ s.image (read F.apply)) (hne : x ≠ y) :
      (random (Fin n → ZMod p)).avg
        (fun l => if hash l x = hash l y then 1 else 0) ≤ 1 / (Fintype.card (ZMod p):ℝ) := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    rw [ZMod.card]
    exact (hash_separates _ _ hne (hb F i hi j hj)).le
  have h := Hash.restrict (random (Fin n → ZMod p)) s (read D) (fun F : Test => read F.apply)
    (hashTag (p := p)) (Hash.hash (p := p)) (by decide) hash_consistent
    (fun i j e ne => ⟨.t,target_separates _ _ e ne⟩) hP hm hF
    (by simpa only [ZMod.card] using hf)
  simpa only [ZMod.card] using h

def info (μ : Law Letter) : Option (Option Test) → Letter → ℝ
  | none => μ.centredInfo id
  | some none => μ.centredInfo D
  | some (some F) => μ.centredInfo F.apply

def varSum (μ : Law Letter) := ∑ i, μ.avg (fun j => info μ i j ^ 2)

theorem block_estimates (μ : Law Letter) (M ε : ℝ) (hm : ∀ F : Test, H μ F.apply ≤ M)
    (he : 0 < ε) (hn : 0 < n) (hv : 2 * varSum μ ≤ n*ε^2) :
    ∃ s ⊆ (μ.iid (Fin n)).support,
      Real.exp (n * (entropy μ * Real.log 2 - ε)) / 2 ≤ (s.card:ℝ) ∧
      (∀ F : Test, ((s.image (read F.apply)).card:ℝ) ≤ Real.exp (n*(M*Real.log 2 + ε))) ∧
      (∀ d, ((s.filter fun i => read D i = d).card:ℝ) ≤
        Real.exp (n*((entropy μ - H μ D)*Real.log 2 + 2*ε))) := by
  have hi : ∀ j, μ.avg (info μ j) = 0 := by
    rintro (_|(_|F)) <;> exact μ.info_mean _
  obtain ⟨s,hs,hw,ht⟩ := μ.typical_weight (info μ) hi n ε he hn hv
  let P := μ.iid (Fin n)
  have hb (p) (hp : p ∈ s) : Real.exp (-(n:ℝ)*(entropy μ*Real.log 2+ε)) ≤ P.mass p ∧
      P.mass p ≤ Real.exp (-(n:ℝ)*(entropy μ*Real.log 2-ε)) := by
    have ha := μ.typical_prob id (ε := ε) p (hs hp)
      (by simpa [Law.typical, info] using ht p hp none)
    have heq : P.prob id p = P.mass p := by
      have hh := hs hp
      change p ∈ P.support at hh
      simp [Law.prob, sum_filter,hh]
    rw [Fintype.card_fin, Law.H_id] at ha
    rw [← heq]
    exact ha
  refine ⟨s,hs,P.count_lower s hw ?_,?_,?_⟩
  · intro p hp
    simpa only [neg_mul] using (hb p hp).2
  · intro F
    have hc := P.count_images (read F.apply) s hs (r := n * (H μ F.apply*Real.log 2 + ε)) (by
      intro p hp
      have h := μ.typical_prob F.apply (ε := ε) p (hs hp)
        (by simpa [Law.typical, info] using ht p hp (some (some F)))
      rw [Fintype.card_fin,neg_mul] at h
      exact h.1)
    have hcc : ((s.image (read F.apply)).card:ℝ) ≤ Real.exp (n * (H μ F.apply*Real.log 2 + ε)) := by
      convert hc using 2
      congr 1
      ext p
      simp
    exact hcc.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (add_le_add_left (mul_le_mul_of_nonneg_right (hm F)
        (Real.log_pos (by norm_num : (1:ℝ) < 2)).le) _) (by positivity)))
  · intro d
    have h := P.count_fiber (read D) s hs (r := n*(entropy μ*Real.log 2+ε))
      (q := n*(H μ D*Real.log 2-ε))
      (by intro p hp; simpa only [neg_mul] using (hb p hp).1)
      (by
        intro p hp
        have h := μ.typical_prob D (ε := ε) p (hs hp)
          (by simpa [Law.typical, info] using ht p hp (some none))
        simp only [Fintype.card_fin,neg_mul] at h
        exact h.2) d
    rw [show (n:ℝ)*(entropy μ*Real.log 2+ε)-n*(H μ D*Real.log 2-ε) =
      n*((entropy μ-H μ D)*Real.log 2+2*ε) by ring] at h
    convert h using 2
    congr 1
    ext i
    simp

end Amp
end C3c.Lower
