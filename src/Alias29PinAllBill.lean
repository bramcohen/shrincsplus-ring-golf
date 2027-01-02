import Alias29PinAllMoment
import Alias29PinEndFactor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
section
variable {H X : Type} [Fintype H] [DecidableEq H]
def allowed (x : Site) (e : Bool) (s : Site) := if e then s=x else s ∈ regions x
def volume (e : Bool) : ℚ := if e then 1 else 6
theorem sideWeight (x : Site) (e : Bool) (s : Site) :
    volume e * side x e s = if allowed x e s then 1 else 0 := by
  cases e <;> simp [volume,side,fill,home,away,allowed]
def extractSite (p : X → Path) (z : X × Column) := ((p z.1).site 44,z.2)
def picked (p : X → Path) (w : Path) (S : Finset X) (r : Run) (e : Bool) :=
  ((pool p w S r).filter (fun x => allowed (w.site 44) e ((p x).site 44))) ×ˢ (univ : Finset Column)
theorem fiberPicked (p : X → Path) (w : Path) (S : Finset X) (r : Run) (e : Bool)
    (y : Site × Column) :
    ((picked p w S r e).filter (fun x => extractSite p x=y)).card ≤
      if allowed (w.site 44) e y.1 then ((pool p w S r).filter (fun x => (p x).site 44=y.1)).card else 0 := by
  split
  · apply card_le_card_of_injOn Prod.fst
    · rintro ⟨x,c⟩ h
      obtain ⟨v,z⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_product.mp v).1).1,congrArg Prod.fst z⟩
    intro x hx z hz q
    exact Prod.ext q (congrArg (fun t : Site × Column => t.2) ((mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm))
  rename_i h
  rw [nonpos_iff_eq_zero,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨v,z⟩ := mem_filter.mp hx
  apply h
  rw [←z]
  exact (mem_filter.mp (mem_product.mp v).1).2
variable {p : X → Path} {S : Finset X} {M : ℚ} {w : Path} {u : ℕ}
    {key : X → Fin u} {g : Status} {r : Run}
def oneFee (u : ℕ) (g : Status) (r : Run) (e : Bool) := if e then ordinaryFee u g r else startPin u 9 44 g
theorem pickedRate (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w S 9 M g) (v : bandValid g r none)
    (e : Bool) (y : Site × Column) :
    (((picked p w S r e).filter (fun x => extractSite p x=y)).card:ℚ) ≤
      M * oneFee u g r e * 1020 * volume e * (side (w.site 44) e y.1 / Fintype.card Column) := by
  rw [cardColumn,Nat.cast_ofNat,←mul_div_assoc,mul_assoc _ (volume e),sideWeight]
  refine (Nat.cast_le.mpr (fiberPicked p w S r e y)).trans ?_
  split
  · rw [mul_one,mul_div_cancel_right₀ _ (by norm_num : (1020:ℚ) ≠ 0)]
    let T := (pool p w S r).filter fun x => (p x).site 44=y.1
    have sub : T ⊆ S := (filter_subset _ _).trans (filter_subset _ _)
    cases e with
    | false =>
      exact sparseCount (initialPin hw old sub (t:=44) (readyLate old (by decide))
        le_rfl (y:=y.1) (fun _ hx => (mem_filter.mp hx).2))
    | true =>
      exact ordinaryCount hu hw old sub v.1 v.2.1
        (fun _ hx => (mem_filter.mp (mem_filter.mp hx).1).2)
  simp
#print axioms pickedRate
end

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
