module

public import C3c.Lower.Vector

@[expose] public section
/-! Connecting the integer histograms of the certificate to the finite
probability space on the sixteen fair-bit outcomes. -/

noncomputable section
namespace C3c.Lower.Mixed
open Finset

abbrev Sample := (ℤ × Atom) × ℕ
def den := 2*10^18

theorem fair_ok : fairTable.Nodup ∧ (fairTable.map Prod.snd).sum = den ∧
    ∀ p ∈ fairTable, 0 < p.2 := by decide +kernel

private theorem sum_weights (l : List Sample) :
    (l.map (fun p => (p.2 : ℝ)/den)).sum = ((l.map Prod.snd).sum:ℝ)/den := by
  induction l with
  | nil => simp
  | cons p l ih => simp [ih,add_div]

def draw : Law Sample where
  support := fairTable.toFinset
  mass p := if p ∈ fairTable then (p.2:ℝ)/den else 0
  positive p hp := by
    have h := List.mem_toFinset.mp hp
    rw [ite_eq_left h]
    exact div_pos (by exact_mod_cast fair_ok.2.2 p h) (by norm_num [den])
  outside p hp := by simp [List.mem_toFinset] at hp; simp [hp]
  total := by
    refine Eq.trans (sum_congr rfl (g := fun p : Sample => (p.2:ℝ)/den)
      (fun _ hp => ite_eq_left (List.mem_toFinset.mp hp))) ?_
    rw [List.sum_toFinset _ fair_ok.1,
      sum_weights, fair_ok.2.1, div_self (by norm_num [den])]

theorem mem_draw (p : Sample) : p ∈ draw.support ↔ p ∈ fairTable := List.mem_toFinset

theorem hist_entropy {β : Type} [DecidableEq β] (f : ℤ × Atom → β) :
    H draw (fun i => f i.1) = bits den (histogram fairTable f) := by
  let h := fun v => ((fairTable.filter fun p => decide (f p.1 = v)).map Prod.snd).sum
  let vs := (fairTable.map (fun p => f p.1)).eraseDups
  have hp (v : β) : draw.prob (fun i => f i.1) v = (h v:ℝ)/den := by
    let l := fairTable.filter fun p => decide (f p.1 = v)
    unfold Law.prob
    refine Eq.trans (sum_congr (s₂ := l.toFinset) (g := fun p : Sample => (p.2:ℝ)/den) ?_ ?_) ?_
    · ext i; simp [mem_draw,l]
    · intro i hi
      exact ite_eq_left ((List.mem_filter.mp (List.mem_toFinset.mp hi)).1)
    rw [List.sum_toFinset _ (show l.Nodup from fair_ok.1.filter _)]
    exact sum_weights l
  change -(∑ v ∈ _, draw.prob (fun i => f i.1) v * log₂ (draw.prob (fun i => f i.1) v)) = _
  have hh : histogram fairTable f = vs.map h := rfl
  rw [hh]
  unfold bits
  simp only [List.map_map]
  have hh' := List.sum_toFinset ((fun n : ℕ => (n:ℝ)/den * log₂ ((n:ℝ)/den)) ∘ h)
    (show vs.Nodup from List.nodup_eraseDups)
  rw [← hh']
  refine congrArg (fun x : ℝ => -x) ?_
  refine sum_congr ?_ (fun v _ => by rw [hp]; rfl)
  ext v
  simp [vs,mem_draw]

def bit (p : Sample) := p.1.1
def atom (p : Sample) := p.1.2
def ia (p : Sample) := (atom p).i
def ja (p : Sample) := (atom p).j
def wa (p : Sample) := (atom p).w
def ea (p : Sample) := E (atom p)
def da (p : Sample) := A (bit p) (atom p)
def db (p : Sample) := B (bit p) (atom p)
def other (p : Sample) := y (bit p) (atom p)
def msg (p : Sample) := (bit p,ea p)

theorem bits_twice (d : ℕ) (l : List ℕ) :
    bits (2*d) (l.map (fun n => 2*n)) = bits d l := by
  unfold bits
  rw [List.map_map]
  simp only [Function.comp_def,Nat.cast_mul,Nat.cast_ofNat,
    mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem bits_fair (d : ℕ) (hd : 0 < d) (l : List ℕ) :
    bits (2*d) (l.flatMap (fun n => [n,n])) =
      (l.sum : ℝ)/d + bits d l := by
  unfold bits
  induction l with
  | nil => simp
  | cons n l ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,
      List.sum_cons,Nat.cast_add]
    have hh : 2*((n:ℝ)/↑(2*d:ℕ) * log₂ (n/↑(2*d:ℕ):ℝ)) =
        (n:ℝ)/d * (log₂ ((n:ℝ)/d)-1) := by
      by_cases hn : n = 0
      · simp [hn]
      push_cast
      rw [mul_comm (2:ℝ) d, ← div_div]
      unfold log₂
      rw [Real.log_div (by positivity) (by norm_num)]
      have ht := (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'
      field_simp
    rw [add_div]
    linarith

theorem H_ia : H draw ia = I := by
  have h := hist_entropy (fun p => p.2.i)
  unfold den at h
  rw [show histogram fairTable (fun p => p.2.i) =
    (histogram table Atom.i).map (fun n => 2*n) by decide +kernel,bits_twice] at h
  exact h

theorem H_ja : H draw ja = G := by
  have h := hist_entropy (fun p => p.2.j)
  unfold den at h
  rw [show histogram fairTable (fun p => p.2.j) =
    (histogram table Atom.j).map (fun n => 2*n) by decide +kernel,bits_twice] at h
  exact h

theorem H_wa : H draw wa = Hw := by
  have h := hist_entropy (fun p => p.2.w)
  unfold den at h
  rw [show histogram fairTable (fun p => p.2.w) =
    (histogram table Atom.w).map (fun n => 2*n) by decide +kernel,bits_twice] at h
  exact h

theorem H_ea : H draw ea = e₀ := by
  have h := hist_entropy (fun p => E p.2)
  unfold den at h
  rw [show histogram fairTable (fun p => E p.2) =
    (histogram table E).map (fun n => 2*n) by decide +kernel,bits_twice] at h
  exact h

theorem H_msg : H draw msg = 1+e₀ := by
  have h := hist_entropy (fun p => (p.1,E p.2))
  unfold den at h
  rw [show histogram fairTable (fun p => (p.1,E p.2)) =
    (histogram table E).flatMap (fun n => [n,n]) by decide +kernel,
    bits_fair _ (by norm_num), show (histogram table E).sum = 10^18 by decide +kernel,
    div_self (by norm_num)] at h
  exact h

theorem H_draw : entropy draw = 1+U₀ := by
  have h := hist_entropy id
  unfold den at h
  rw [show histogram fairTable id =
    (histogram table id).flatMap (fun n => [n,n]) by decide +kernel,
    bits_fair _ (by norm_num),show (histogram table id).sum = 10^18 by decide +kernel,
    div_self (by norm_num)] at h
  refine Eq.trans ?_ h
  rw [← draw.H_id]
  refine le_antisymm (draw.H_mono ?_) (draw.H_mono (fun _ _ _ _ e => congrArg Prod.fst e))
  have ht : ∀ p ∈ fairTable, ∀ q ∈ fairTable, p.1 = q.1 → p = q := by decide +kernel
  exact fun i hi j hj => ht i ((mem_draw i).mp hi) j ((mem_draw j).mp hj)

theorem H_difference : H draw (fun p => da p - db p) ≤ Q := by
  have h := hist_entropy (fun p => (p.2.w, A p.1 p.2 - B p.1 p.2))
  exact le_trans (draw.H_mono (fun _ _ _ _ e => congrArg Prod.snd e)) h.le

theorem correction_budget : I+G < e₀/2 := by linarith [bounds_I,bounds_G,bounds_e₀]

end C3c.Lower.Mixed
