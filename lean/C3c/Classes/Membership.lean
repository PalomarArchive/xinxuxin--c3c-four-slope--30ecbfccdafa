module

public import C3c.Classes.Tables

/-! Membership of the two projected correction constructions. Only recovery
of each axis from its binary image and correction string is needed. -/

@[expose] public section

namespace C3c.Classes

variable {Ω G : Type} [Fintype Ω] [AddCommGroup G] (μ : Law Ω)
  (S T : Ω → G) {n m : ℕ} (φ : G →+ Bits n)

lemma Law.decoder {A B C : Type} [Fintype B] [Fintype C]
    {X : Ω → A} {Y : Ω → B} {U : Ω → C}
    (h : ∀ i j, Y i = Y j → U i = U j → X i = X j) : μ.cond X Y ≤ μ.H U := by
  have he : μ.H (fun i => (X i,Y i)) ≤ μ.H (fun i => (Y i,U i)) := by
    apply μ.mono
    intro i j e
    obtain ⟨hy,hu⟩ := Prod.mk.inj e
    rw [hy,h i j hy hu]
  unfold Law.cond
  linarith only [he,μ.subadd Y U]

def Decodes (U : Ω → Fin n → Fin 4) :=
  ∀ i j, φ (S i) = φ (S j) → U i = U j → S i = S j

variable {U V : Ω → Fin n → Fin 4}

lemma axis_cost (hs : Decodes S φ U) : μ.H S ≤ (n:ℝ) + μ.H U := by
  have h : μ.H S ≤ μ.H (fun i => (φ (S i),U i)) := by
    apply μ.mono
    intro i j e
    exact hs i j (Prod.mk.inj e).1 (Prod.mk.inj e).2
  exact h.trans ((μ.subadd (φ ∘ S) U).trans (add_le_add_left (bits_entropy μ (φ ∘ S)) _))

lemma correction_bin [Fintype G] (hm : 1.8 * (n:ℝ) ≤ m)
    (hs : Decodes S φ U) (ht : Decodes T φ V)
    (hu : μ.H U ≤ 0.000036 * n) (hv : μ.H V ≤ 0.000036 * n) :
    Bin μ S T (1/50000) m := by
  refine ⟨n,φ,?_⟩
  constructor
  · refine (μ.decoder (U := U) ?_).trans (by linarith only [hu, hm])
    intro i j he h
    obtain ⟨et,ew⟩ := Prod.mk.inj he
    simp only [map_sub,et] at ew
    exact hs i j (by simpa using congrArg (· + φ (T j)) ew) h
  · refine (μ.decoder (U := V) ?_).trans (by linarith only [hv, hm])
    intro i j he h
    obtain ⟨es,ew⟩ := Prod.mk.inj he
    simp only [map_sub,es] at ew
    exact ht i j (by simpa using congrArg (φ (S j) - ·) ew) h

lemma correction_product (hm : 1.8 * (n:ℝ) ≤ m)
    (hs : Decodes S φ U) (hu : μ.H U ≤ 0.000036 * n) : ProdClass μ S T m := by
  have hn : (0:ℝ) ≤ n := by positivity
  refine ⟨m,le_rfl, Blocks.leaf (by positivity) (Or.inl ⟨n,φ,by linarith,?_⟩)⟩
  exact (μ.decoder (U := U) hs).trans (by linarith)

lemma correction_excess [Fintype G] (hm : 1.8 * (n:ℝ) ≤ m)
    (hs : Decodes S φ U) (ht : Decodes T φ V)
    (hu : μ.H U ≤ 0.000036 * n) (hv : μ.H V ≤ 0.000036 * n) :
    Exc μ S T 2 m := by
  have hd : μ.H (fun i => S i - 2 • T i) ≤ μ.H S + μ.H T := by
    refine le_trans (μ.mono ?_) (μ.subadd S T)
    intro i j e
    rw [(Prod.mk.inj e).1,(Prod.mk.inj e).2]
  unfold Exc
  simp only [Profile.E,profile]
  linarith only [hd,axis_cost μ S φ hs,axis_cost μ T φ ht,hu,hv,hm,
    show (0:ℝ) ≤ n by positivity]

def Membership (m : ℕ) := Bin μ S T (1/50000) m ∧ ProdClass μ S T m ∧ Exc μ S T 2 m

lemma typed_membership [Fintype G] {t : Table} {d : ℕ} (hv : Verified t d)
    (z : Ω → Fin n → Letter) (htype : ∀ i, HasType t d (z i)) (hm : 1.8 * (n:ℝ) ≤ m)
    (hs : Decodes S φ (fun i j => (z i j).2.1))
    (ht : Decodes T φ (fun i j => (z i j).2.2)) : Membership μ S T m := by
  obtain ⟨hu,hv⟩ := table_entropies μ z htype hv
  exact ⟨correction_bin μ S T φ hm hs ht hu hv, correction_product μ S T φ hm hs hu,
    correction_excess μ S T φ hm hs ht hu hv⟩

lemma mixed_membership [Fintype G] (z : Ω → Fin n → Letter)
    (hz : ∀ i, HasType mixed (10^18) (z i)) (hm : 1.821457291947134349 * (n:ℝ) ≤ m)
    (hs : Decodes S φ (fun i j => (z i j).2.1))
    (ht : Decodes T φ (fun i j => (z i j).2.2)) : Membership μ S T m :=
  typed_membership μ S T φ mixed_check z hz
    (by linarith [show (0:ℝ) ≤ n by positivity]) hs ht

lemma single_membership {l : ℕ} (z : Ω → Fin n → Letter)
    (hz : ∀ i, HasType single (10^56) (z i))
    (hm : 1.82145729206831573569380010423560721906823644489349 * (n:ℝ) ≤ m)
    (b y : Ω → Bits n) (f g : Bits n → (Fin n → Fin 4) → Fin l → ZMod 11) :
    Membership μ (fun i => (b i, f (b i) (fun j => (z i j).2.1)))
      (fun i => (y i, g (y i) (fun j => (z i j).2.2))) m := by
  apply typed_membership μ _ _ (AddMonoidHom.fst _ _) single_check z hz
    (by linarith [show (0:ℝ) ≤ n by positivity])
  · intro i j he hu
    change b i = b j at he
    dsimp only at hu ⊢
    rw [he,hu]
  · intro i j he hv
    change y i = y j at he
    dsimp only at hv ⊢
    rw [he,hv]

end C3c.Classes
