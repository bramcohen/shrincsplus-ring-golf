import Alias29PinAllMoment
import Alias29PinEndFactor
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 8200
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
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
