module

public import C3c.Cond292.Split
public import C3c.Cond292.MixedRate

@[expose] public section

/-! Simultaneous entropy bounds for the six residue observations. -/
noncomputable section
open Real
namespace Cond292.Mixed.Split

variable {n p m l : ℕ} (e : Layout n p m)

lemma bits_five (l : ℕ) : log (Fintype.card (Hash.Tag 5 l)) = l*log 5 := by
  simp [Hash.Tag, ZMod.card, log_pow]

lemma read_le (f : Letter → ℤ) (h : Mat n p m l) :
    (table.iid n).H (read e f h) ≤ n*table.H f := by
  rw [← Law.entropy_block]
  exact (table.iid n).H_le fun _ _ he => congrArg (project e h) he

lemma bits_two (m : ℕ) : log (Fintype.card (Hash.Tag 2 m)) = m*log 2 := by
  simp [Hash.Tag, ZMod.card, log_pow]

lemma plus_eq (h : Mat n p m l) :
    read e A h + read e B h = read e (A+B) h := by
  funext i
  exact (map_add (project e h) (A ∘ i) (B ∘ i)).symm

lemma plus_le (h : Mat n p m l) :
    (table.iid n).H (read e A h + read e B h) ≤
      n*table.H W + (m*log 2 + l*log 5) := by
  rw [plus_eq]
  let X := read e (A+B) h
  let Y (i : Word n) := W ∘ i
  let Z (i : Word n) : Hash.Tag 2 m × Hash.Tag 5 l :=
    (fun j => high ((X i).2.1 j), (X i).2.2)
  have he : (table.iid n).H X ≤ (table.iid n).H (fun i => (Y i,Z i)) := by
    apply Law.H_le
    intro i j hij
    have hy (k) : (((A+B) (i k) : ℤ) : ZMod 2) = (A+B) (j k) := by
      simp only [Pi.add_apply,Int.cast_add]
      exact congrFun (congrArg Prod.fst hij) k
    refine Prod.ext (funext fun k => hy (e.symm (.inl k))) (Prod.ext ?_
      (congrArg (fun z => z.2.2) hij))
    funext k
    apply recover
    · change low (check e h.1 ((A+B) ∘ i) k) = low (check e h.1 ((A+B) ∘ j) k)
      simp only [check,head,tail,Function.comp_apply,map_add,map_sum,map_mul,map_intCast,hy]
    · exact congrArg (fun z => z.2.1 k) hij
  refine he.trans (((table.iid n).joint_le Y Z).trans (add_le_add ?_ ?_))
  · exact (table.entropy_block n W).le
  · apply ((table.iid n).H_card_univ Z).trans
    rw [Fintype.card_prod, Nat.cast_mul, log_mul (by positivity) (by positivity),
      bits_two,bits_five]

lemma minus_eq (h : Mat n p m l) : read e A h - read e B h = read e Q h := by
  funext i
  exact (map_sub (project e h) (A ∘ i) (B ∘ i)).symm

lemma target_eq (h : Mat n p m l) : read e A h - 2 • read e B h = read e D h := by
  funext i
  have he : D ∘ i = A ∘ i - 2 • (B ∘ i) := by funext j; simp [D, two_smul, two_mul]
  simp only [read, Pi.sub_apply, Pi.smul_apply, he, map_sub, map_nsmul]

lemma both_le (h : Mat n p m l) : (table.iid n).H (both e h) ≤ n*table.H J := by
  rw [← Law.entropy_block]
  apply Law.H_le
  intro i j he
  exact Prod.ext (congrArg (project e h) (funext fun k => congrArg Prod.fst (congrFun he k)))
    (congrArg (project e h) (funext fun k => congrArg Prod.snd (congrFun he k)))

def δ := ε/8

structure Long (n : ℕ) : Prop where
  pos : 0 < (n:ℝ)
  overhead : 3 ≤ n*δ
  varianceD : table.variance (table.info D) ≤ n*δ^2
  varianceF : table.variance (table.info F) ≤ n*δ^2
  varianceJ : table.variance (table.info J) ≤ n*δ^2
  varianceP : table.variance (table.info P) ≤ n*δ^2
  varianceC : table.variance (table.info C) ≤ n*δ^2

lemma matrix_exists (hn : Long n) (hr : n*e₀ ≤ m*log 2 + l*log 5)
    (hl : n*(e₀/2) ≤ l*log 5) (hr' : m*log 2 + l*log 5 ≤ n*(e₀+ε)) :
    ∃ h : Mat n p m l, Bounds n ((table.iid n).profile (read e A h) (read e B h)) := by
  let ν := draw n p m l
  let μ := table.iid n
  have he : 0 < δ := by norm_num [δ, ε]
  have hq : 0 < prob l := by unfold prob; positivity
  have hq' : -log (prob l) = l*log 5 := by rw [prob, log_inv, neg_neg, bits_five]
  have ht : 0 < twoProb m := by unfold twoProb; positivity
  have hq₂ : -log (twoProb m * prob l) = m*log 2 + l*log 5 := by
    rw [log_mul ht.ne' hq.ne',neg_add,hq',twoProb,log_inv,neg_neg,bits_two]
  have he' : table.H J - table.H C ≤ e₀/2 := by
    unfold e₀
    linarith only [HD.1,HF.2,HJ.2,HC.1]
  have he'' : table.H D - table.H P ≤ e₀/2 := by
    unfold e₀
    linarith only [HD.2,HF.2,HP]
  have hd := table.side_compressed ν D F P (read e D) hn.pos he (mul_pos ht hq) hq
    ((mul_le_mul_of_nonneg_left he'' hn.pos.le).trans (hl.trans hq'.ge))
    (hr.trans hq₂.ge) hn.varianceD hn.varianceP hn.varianceF (separateD e)
  have hj := table.compressed ν J C (both e) hn.pos he hq
    ((mul_le_mul_of_nonneg_left he' hn.pos.le).trans (hl.trans hq'.ge))
    hn.varianceJ hn.varianceC (separateJ e)
  let G (h : Mat n p m l) := μ.H (read e D h) + μ.H (both e h)
  have hh : ν.E (fun h => -1*G h) ≤ -1*(n*table.H D + n*table.H J - n*ε) := by
    rw [Law.E_mul, show G = (fun h => μ.H (read e D h) + μ.H (both e h)) from rfl, Law.E_add]
    have ho := hn.overhead
    unfold μ
    unfold δ at hd hj ho
    linarith only [hd,hj,ho,two.2,
      log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  obtain ⟨h,hh⟩ := ν.E_some _ _ hh
  unfold G μ at hh
  refine ⟨h, read_le e A h, read_le e B h, (plus_le e h).trans ?_, ?_, ?_, ?_⟩
  · linarith only [hr']
  · change (table.iid n).H (read e A h - read e B h) ≤ _
    rw [minus_eq]
    exact read_le e Q h
  · change _ ≤ (table.iid n).H (read e A h - 2 • read e B h)
    rw [target_eq]
    linarith only [hh,both_le e h]
  · change _ ≤ (table.iid n).H (both e h)
    linarith only [hh,read_le e D h]

end Cond292.Mixed.Split
