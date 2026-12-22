module

public import C3c.Lower.Blocks

@[expose] public section
/-! Decoding the four linear projections of a block into integer graphs. -/
noncomputable section
namespace C3c.Lower.Amp
open Noise Finset
open scoped Classical

variable {n : ℕ}

def edge (b : ℤ) (x : Block n) :=
  (encoding b n (read Test.minus.apply x), encoding b n (read Test.t.apply x))

theorem edge_diff (b : ℤ) (x : Block n) :
    diff (edge b x) = encoding b n (read D x) := by
  rw [diff,edge,← map_sub]
  congr 1
  funext i
  simp [read,D,Test.apply]
  ring

theorem edge_sum (b : ℤ) (x : Block n) :
    (edge b x).1 + 1*(edge b x).2 = encoding b n (read Test.s.apply x) := by
  simp only [edge,one_mul,← map_add]
  congr 1
  funext i
  simp [read,Test.apply]

theorem edge_double (b : ℤ) (x : Block n) :
    (edge b x).1 + 2*(edge b x).2 = encoding b n (read Test.plus.apply x) := by
  simp only [edge,two_mul,← map_add]
  congr 1
  funext i
  simp [read,Test.apply]

theorem realize (G : Finset (Block n)) (hi : Set.InjOn (read D) (G : Set (Block n)))
    {M : ℝ} (hm : ∀ F : Test, ((G.image (read F.apply)).card : ℝ) ≤ M) :
    ∃ (A B : Finset ℤ) (T : Finset Letter), T ⊆ A ×ˢ B ∧ Set.InjOn diff ↑T ∧
      (T.image diff).card = G.card ∧ (size A B T : ℝ) ≤ M := by
  obtain ⟨b,_,hb⟩ := exists_encoding (G.image (read D))
  let T := G.image (edge b)
  let A := T.image Prod.fst
  let B := T.image Prod.snd
  have h : Set.InjOn (diff ∘ edge b) (G : Set (Block n)) := by
    intro x hx y hy e
    simp only [Function.comp_apply,edge_diff] at e
    exact hi hx hy (hb (mem_image_of_mem _ hx) (mem_image_of_mem _ hy) e)
  have haux (f : Letter → ℤ) (F : Test)
      (he : ∀ x, f (edge b x) = encoding b n (read F.apply x)) :
      ((T.image f).card:ℝ) ≤ M := by
    have eq : T.image f = (G.image (read F.apply)).image (encoding b n) := by
      unfold T
      rw [image_image,image_image]
      exact image_congr fun x _ => he x
    rw [eq]
    exact le_trans (Nat.cast_le.mpr card_image_le) (hm _)
  refine ⟨A,B,T, fun i hi => mem_product.mpr
    ⟨mem_image_of_mem _ hi,mem_image_of_mem _ hi⟩,?_,?_,?_⟩
  · intro i hi j hj e
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact congrArg (edge b) (h hx hy e)
  · unfold T
    rw [image_image,card_image_of_injOn h]
  · unfold size
    simp only [Nat.cast_max,max_le_iff]
    exact ⟨⟨haux _ .minus (fun _ => rfl),haux _ .t (fun _ => rfl)⟩,
      haux _ .s (edge_sum b),haux _ .plus (edge_double b)⟩

end C3c.Lower.Amp
