module

public import C3c.Lower.LogBounds
public import C3c.Lower.Digits

@[expose] public section

/-!
The mixed profile certificate. Each histogram is checked against the original
table, including the independent fair bit for the difference. All integer
witnesses for logarithms are verified by kernel reduction.
-/
namespace C3c.Lower.Mixed

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

theorem bounds_I :
    0.00003510737667285359 ≤ I ∧ I ≤ 0.00003510737667285361 := by
  have counts : histogram table Atom.i =
      [43036, 1703785018878, 999998296214938086] := by decide +kernel
  unfold I
  rw [counts]
  have h0 := LogBounds.bounds_inv 250000000000000000 10759 44 444014493362241468542231
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := LogBounds.bounds_inv 500000000000000000 851892509439 19 191628252594441367654590
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 := LogBounds.bounds_inv 500000000000000000 499999148107469043 0 24580443535542434
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [bits, List.sum_cons] at *
  constructor <;> linarith

theorem bounds_G :
    0.00000000205966872608 ≤ G ∧ G ≤ 0.0000000020596687261 := by
  have counts : histogram table Atom.j =
      [999999999941891384, 58108616] := by decide +kernel
  unfold G
  rw [counts]
  have h0 := LogBounds.bounds_inv 125000000000000000 124999999992736423 0 838330121385
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := LogBounds.bounds_inv 125000000000000000 7263577 34 340024569500299045525076
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [bits, List.sum_cons] at *
  constructor <;> linarith

theorem bounds_Hw :
    0.05748519622359265467 ≤ Hw ∧ Hw ≤ 0.05748519622359265469 := by
  have counts : histogram table Atom.w =
      [993373862192034719, 6626137807965281] := by decide +kernel
  unfold Hw
  rw [counts]
  have h0 := LogBounds.bounds_inv 1000000000000000000 993373862192034719 0 95913080296945730034
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := LogBounds.bounds_inv 1000000000000000000 6626137807965281 7 72376160762928649108836
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [bits, List.sum_cons] at *
  constructor <;> linarith

theorem bounds_e₀ :
    0.0574730484104548807 ≤ e₀ ∧ e₀ ≤ 0.05747304841045488072 := by
  have counts : histogram table E =
      [6624438543098073, 4630200404, 993375556826628456, 73067] := by decide +kernel
  unfold e₀
  rw [counts]
  have h0 := LogBounds.bounds_inv 1000000000000000000 6624438543098073 7 72379861011047018830675
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := LogBounds.bounds_inv 250000000000000000 1157550101 27 276862782165266655616502
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 := LogBounds.bounds_inv 125000000000000000 124171944603328557 0 95888468829579991953
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 := LogBounds.bounds_inv 1000000000000000000 73067 43 436377733543354795863650
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [bits, List.sum_cons] at *
  constructor <;> linarith

theorem bounds_parity :
    0.05747294704750177713 ≤ parity ∧ parity ≤ 0.05747294704750177715 := by
  have counts : histogram table (fun a => E a % 2) =
      [6624443173298477, 993375556826701523] := by decide +kernel
  unfold parity
  rw [counts]
  have h0 := LogBounds.bounds_inv 1000000000000000000 6624443173298477 7 72379850927226656986620
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := LogBounds.bounds_inv 1000000000000000000 993375556826701523 0 95888468828518828350
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [bits, List.sum_cons] at *
  constructor <;> linarith

theorem bounds_U₀ :
    0.05750805230207578728 ≤ U₀ ∧ U₀ ≤ 0.0575080523020757873 := by
  have counts : histogram table id =
      [43036, 4573659687, 6624438541560205, 1699209864359, 73067, 1494832, 56540717, 993373857616764097] := by decide +kernel
  unfold U₀
  rw [counts]
  have h0 := LogBounds.bounds_inv 250000000000000000 10759 44 444014493362241468542231
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := LogBounds.bounds_inv 1000000000000000000 4573659687 27 277040038310750573769287
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 := LogBounds.bounds_inv 200000000000000000 1324887708312041 7 72379861014396245369595
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h3 := LogBounds.bounds_inv 1000000000000000000 1699209864359 19 191667045228219988915350
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h4 := LogBounds.bounds_inv 1000000000000000000 73067 43 436377733543354795863650
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h5 := LogBounds.bounds_inv 62500000000000000 93427 39 392831537855869469937815
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h6 := LogBounds.bounds_inv 1000000000000000000 56540717 34 340419188654771905274656
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h7 := LogBounds.bounds_inv 1000000000000000000 993373857616764097 0 95913146744438496952
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [bits, List.sum_cons] at *
  constructor <;> linarith

theorem bounds_Q :
    0.06411147187176337368 ≤ Q ∧ Q ≤ 0.0641114718717633737 := by
  have counts : histogram fairTable (fun (b,a) => (a.w, A b a - B b a)) =
      [4573775790, 4573775790, 6626137807965281, 6626137807965281, 1986747715236517858] := by decide +kernel
  unfold Q
  rw [counts]
  have h0 := LogBounds.bounds_inv 200000000000000000 457377579 28 287039672085216078368153
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h1 := LogBounds.bounds_inv 2000000000000000000 6626137807965281 8 82376160762928649108836
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  have h2 := LogBounds.bounds_inv 1000000000000000000 993373857618258929 0 95913146722728778131
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [bits, List.sum_cons] at *
  constructor <;> linarith

theorem mixed_s :
    1.0000175546009263515 ≤ mixed.s ∧ mixed.s ≤ 1.0000175546009263517 := by
  have h0 := LogBounds.bounds_inv 1000000000000000000 999986640833353493 0 192733322094399424
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [mixed, γ, u, x] at h0 ⊢
  constructor <;> linarith [bounds_I]

theorem mixed_t :
    1.0000175546009263379 ≤ mixed.t ∧ mixed.t ≤ 1.0000175546009263381 := by
  have h0 := LogBounds.bounds 1000013359166646507 1000000000000000000 0 192730747355029339
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [mixed, γ, u, x] at h0 ⊢
  constructor <;> linarith [bounds_G]

theorem mixed_plus :
    1.0000175546009262579 ≤ mixed.plus ∧ mixed.plus ≤ 1.0000175546009262581 := by
  have h0 := LogBounds.bounds 61290806835426599 31250000000000000 0 9718145068564874437379
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [mixed, γ, u, x] at h0 ⊢
  constructor <;> linarith [bounds_Hw, bounds_e₀]

theorem mixed_minus :
    1.0000175546009263063 ≤ mixed.minus ∧ mixed.minus ≤ 1.0000175546009263065 := by
  have h0 := LogBounds.bounds 63709193164573401 31250000000000000 1 10276453769922665896610
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [mixed, γ, u, x] at h0 ⊢
  constructor <;> linarith [bounds_Q]

theorem mixed_D :
    3.1923102475214490074 ≤ mixed.D ∧ mixed.D ≤ 3.1923102475214490076 := by
  have h0 := LogBounds.bounds 1015485688006527437 200000000000000000 2 23440980016927624567803
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [mixed, γ, u, x] at h0 ⊢
  constructor <;> linarith [bounds_e₀]

theorem mixed_J :
    1.0570161528164063992 ≤ mixed.J ∧ mixed.J ≤ 1.0570161528164063994 := by
  have h0 := LogBounds.bounds_inv 200000000000000000000000000000000000 199925137981112880257169238925551579 0 5401164088163147446
    (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)
  norm_num [mixed, γ, u, x] at h0 ⊢
  constructor <;> linarith [bounds_U₀]

theorem mixed_M :
    1.0000175546009263515 ≤ mixed.M ∧ mixed.M ≤ 1.0000175546009263517 := by
  unfold Profile.M
  constructor
  · exact le_max_of_le_left (le_max_of_le_left (by linarith [mixed_s]))
  · simp only [max_le_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [mixed_s, mixed_t, mixed_plus, mixed_minus]

theorem collision_bounds :
    max (max (e₀ - parity) (U₀ - Hw)) (max I G) < e₀/2 ∧
    1 + e₀/2 < γ := by
  unfold γ
  simp only [max_lt_iff]
  refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_⟩ <;>
    linarith [bounds_e₀, bounds_parity, bounds_U₀, bounds_Hw, bounds_I, bounds_G]

/-- L-Cert, including the upper endpoint of the reported interval. -/
theorem certificate :
    mixed.D > mixed.M ∧ 2*mixed.M > mixed.J ∧
    Φ mixed.M mixed.D mixed.J > c₁ ∧
    Φ mixed.M mixed.D mixed.J < 1699226404943129 / 10^15 := by
  have hM := mixed_M
  have hD := mixed_D
  have hJ := mixed_J
  have hd : 0 < mixed.M + mixed.D - mixed.J := by linarith
  unfold Φ c₁
  refine ⟨by linarith, by linarith, (lt_div_iff₀ hd).mpr ?_, (div_lt_iff₀ hd).mpr ?_⟩ <;>
    linarith

end C3c.Lower.Mixed
