import Alias29PinAllSites
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
structure Whole (H : Type) where
  run : H → Run
  marks : H → Option Pin
  team : Finset H
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {M : H → ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : H → Status}
namespace Whole
variable (t : Whole H)
def live (j : H) := ((t.run j).atSlot 7).live
def fits (g : H → Status) :=
  (∀ j, bandValid (g j) (t.run j) (t.marks j)) ∧
  ∀ j ∈ t.team, t.marks j=none ∧ (t.live j=true ∨ t.run j=.dark)
def space (p : X → Path) (w : Path) (S : H → Finset X) (j : H) :=
  if j ∈ t.team then picked p w (S j) (t.run j) (t.live j)
  else bandBox p w (S j) (t.run j) (t.marks j)
def price (u : ℕ) (g : H → Status) (j : H) :=
  if j ∈ t.team then oneFee u (g j) (t.run j) (t.live j)*volume (t.live j)
  else bandCost u (g j) (t.run j) (t.marks j)
def bill (u : ℕ) (g : H → Status) :=
  (∏ j, t.price u g j)*jointPrice (fun j : ↥t.team => t.live j.val)
theorem total (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j, Paired.History p key w (S j) 9 (M j) (g j)) (v : t.fits g) :
    (∑ a ∈ Fintype.piFinset (t.space p w S),
      fraction (w.site 44) (observe t.team (fun _ => extractSite p) a)) ≤
      ((∏ j, M j)*1020^(Fintype.card H))*t.bill u g := by
  let C (j : H) := M j * t.price u g j * 1020
  have k : (∏ j, C j) = ((∏ j, M j)*1020^(Fintype.card H)) * ∏ j, t.price u g j := by
    simp only [C,prod_mul_distrib,prod_const,card_univ]
    ring
  rw [bill,←mul_assoc,←k]
  apply priceWitness t.team (fun _ => extractSite p) (t.space p w S) C (w.site 44)
    (fun j : ↥t.team => t.live j.val)
  · intro j y
    rw [space,if_pos j.property]
    have f := v.1 j.val
    rw [(v.2 _ j.property).1] at f
    have e : C j.val = M j.val * oneFee u (g j.val) (t.run j.val) (t.live j.val) * 1020 *
        volume (t.live j.val) := by
      simp only [C,price,if_pos j.property]; ring
    rw [e]
    exact pickedRate hu hw (old j.val) f (t.live j.val) y
  intro j hj
  simp only [C,space,price,if_neg hj]
  exact priceBand hu hw (old j) (v.1 j)
#print axioms total
end Whole
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
