module

public import C3c.Lower.Defs

@[expose] public section

/-! L-Enc. Signed digits are permitted. One base suffices for the union of
the five finite image sets, and additivity preserves all their linear forms. -/

namespace C3c.Lower

def encode (b : ℤ) : (n : ℕ) → (Fin n → ℤ) → ℤ
  | 0, _ => 0
  | n+1, v => v 0 + b * encode b n (fun i => v i.succ)

theorem encode_add (b : ℤ) (n : ℕ) (u v : Fin n → ℤ) :
    encode b n (u + v) = encode b n u + encode b n v := by
  induction n with
  | zero => simp [encode]
  | succ n ih =>
    simp only [encode, Pi.add_apply]
    rw [show (fun i : Fin n => u i.succ + v i.succ) =
      (fun i => u i.succ) + (fun i => v i.succ) from rfl, ih]
    ring

def encoding (b : ℤ) (n : ℕ) : (Fin n → ℤ) →+ ℤ where
  toFun := encode b n
  map_add' := encode_add b n
  map_zero' := by
    have h := encode_add b n 0 0
    rw [zero_add] at h
    omega

theorem encode_inj {b : ℤ} (hb : 0 < b) (n : ℕ) (u v : Fin n → ℤ)
    (hs : ∀ i, (u i - v i).natAbs < b.natAbs)
    (he : encode b n u = encode b n v) : u = v := by
  induction n with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    rw [encode, encode] at he
    have hd : b ∣ u 0 - v 0 := by
      refine ⟨encode b n (fun i => v i.succ) - encode b n (fun i => u i.succ), ?_⟩
      rw [mul_sub]
      omega
    have h0 := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (hs 0))
    rw [h0] at he
    have ht := ih (fun i => u i.succ) (fun i => v i.succ) (fun i => hs i.succ)
      (mul_left_cancel₀ hb.ne' (add_left_cancel he))
    funext i
    exact Fin.cases h0 (fun j => congrFun ht j) i

theorem exists_encoding {n : ℕ} (s : Finset (Fin n → ℤ)) :
    ∃ b : ℤ, 0 < b ∧ Set.InjOn (encoding b n) ↑s := by
  classical
  let d := fun p : (Fin n → ℤ) × (Fin n → ℤ) =>
    Finset.univ.sup (fun i => (p.1 i - p.2 i).natAbs)
  let m := (s ×ˢ s).sup d
  refine ⟨↑(m+1), by positivity, ?_⟩
  intro u hu v hv huv
  refine encode_inj (by positivity) n u v ?_ huv
  intro i
  rw [Int.natAbs_natCast]
  exact Nat.lt_succ_of_le ((Finset.le_sup (f := fun j => (u j - v j).natAbs)
    (Finset.mem_univ i)).trans (Finset.le_sup (s := s ×ˢ s) (b := (u,v)) (f := d) (Finset.mem_product.mpr ⟨hu,hv⟩)))

theorem encoding_forms (b : ℤ) (n : ℕ) (s t : Fin n → ℤ) :
    let f := encoding b n
    f (s+t) = f s + f t ∧ f (s-t) = f s - f t ∧
      f (s - 2 • t) = f s - 2*f t := by
  simp [map_sub, map_add, two_smul, two_mul]

end C3c.Lower
