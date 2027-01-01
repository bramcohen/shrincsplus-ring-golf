import Uniform2752ReaderTagBlock

/-! ReaderTagLaw2752 §§1–2. The layout and its raw-table fibre form a
dependent pair. Indexing that pair by the raw table avoids any choice
outside the layout image. Keep the private tape as a separate index. -/
namespace Uniform2752.Reader.Prep.Root
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

variable {A U S Y : Type} [Fintype A] [Fintype S] [Fintype Y]
    [DecidableEq A] [DecidableEq U] [DecidableEq S] [DecidableEq Y]
    (f : A → U)

abbrev Layout := ↥(univ.image f)
abbrev Raw (u : Layout f) := {r // f r = u.val}

def split : A ≃ Σ u : Layout f, Raw f u where
  toFun r := ⟨⟨f r,mem_image_of_mem f (mem_univ r)⟩,⟨r,rfl⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨u,h⟩,⟨r,e⟩⟩
    change f r = u at e
    subst u
    rfl

def layouts := (univ.image f).card
def fibre (r : A) := (univ.filter (fun a => f a = f r)).card
def prior (rs : A × S) : ℚ :=
  1 / ((layouts f : ℚ) * fibre f rs.1 * Fintype.card S)

omit [DecidableEq A] [DecidableEq S] in
theorem prior_pos (rs : A × S) : 0 < prior f rs := by
  have h : 0 < layouts f := card_pos.mpr ⟨_,mem_image_of_mem f (mem_univ rs.1)⟩
  have g : 0 < fibre f rs.1 := card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_univ rs.1,rfl⟩⟩
  have : Nonempty S := ⟨rs.2⟩
  unfold prior
  positivity

variable (coin : Draw) (tree : A × S → coin.I → Block Y)

abbrev Leaf := Σ rs, Σ i, (tree rs i).Z

def weight (z : Leaf coin tree) := prior f z.1 * coin.wt z.2.1 * (tree z.1 z.2.1).wt z.2.2
def key (z : Leaf coin tree) : A × S × Y := (z.1.1,z.1.2,(tree z.1 z.2.1).value z.2.2)

omit [DecidableEq A] [DecidableEq S] in
theorem positive (z : Leaf coin tree) : 0 < weight f coin tree z :=
  mul_pos (mul_pos (prior_pos f _) (coin.pos _)) ((tree z.1 z.2.1).pos _)

def leaves : Leaves (A × S × Y) (Leaf coin tree) where
  key := key coin tree
  p := weight f coin tree
  p_nn z := (positive f coin tree z).le

def point (k : A × S × Y) : ℚ := prior f (k.1,k.2.1) * (1 / (Fintype.card Y : ℚ))

theorem mass (k : A × S × Y) :
    (leaves f coin tree).mass k = point f k := by
  obtain ⟨r,s,y⟩ := k
  rw [Leaves.mass, sum_filter]
  change (∑ z : Leaf coin tree, if key coin tree z = (r,s,y) then weight f coin tree z else 0) = _
  unfold Leaf
  rw [Fintype.sum_sigma, Fintype.sum_eq_single (r,s)]
  · rw [Fintype.sum_sigma]
    simp only [key,weight,Prod.mk.injEq,true_and]
    have h (i : coin.I) :
        (∑ z, if (tree (r,s) i).value z = y then
          prior f (r,s) * coin.wt i * (tree (r,s) i).wt z else 0) =
        prior f (r,s) * coin.wt i * (1 / (Fintype.card Y : ℚ)) := by
      rw [← (tree (r,s) i).fibre y, mul_sum]
      simp only [mul_ite,mul_zero]
    simp_rw [h]
    rw [← sum_mul,← mul_sum,coin.total,mul_one]
    rfl
  · intro rs ne
    apply sum_eq_zero
    intro z _
    exact if_neg fun e => ne (congrArg (fun a : A × S × Y => (a.1,a.2.1)) e)

end
end Uniform2752.Reader.Prep.Root
