import Alias29ContactsFront
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset Contacts PhysicalRanks Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 9000

variable {H : Type} [Fintype H] [DecidableEq H] (k : Fin 3)
  (x : Word44 → ℚ) (hx : ∀ v, 0 ≤ x v)
theorem bundle (hq : 0 < Fintype.card H) (e : (H → Ticket) → ℚ) (he : ∀ j, 0 ≤ e j) :
    avg (fun a => Moment.fee Moment.width (e a + through k x hx a)) ≤
    avg e + avg (fun a : H → Core k => avg (totalFront k x hx a)) := by
  let : Nonempty (H → Event.Other k) := ⟨fun _ => ⟨0,by positivity⟩⟩
  rw [decompose k H _,decompose k H e,←avgPlus]
  apply avgMono
  intro a
  rw [←avgPlus]
  apply avgMono
  intro y
  rw [←avgConst (A:=H → Event.Other k) (totalFront k x hx a y),←avgPlus]
  exact avgMono (innerCost k x hx hq e he a y)
theorem ticketCharge (hq : 0 < Fintype.card H) (cap : Fintype.card H ≤ 28)
    (e : (H → Ticket) → ℚ) (he : ∀ j, 0 ≤ e j)
    {c : ℚ} (hc : 0 < c) (small : ∀ v, x v ≤ c)
    (off : ∀ v, Event.width k ≤ v.1.val → x v = 0)
    {F : ℕ → Next} (nz : ∀ b ≤ 11, ∀ s j, 0 ≤ F b s j)
    (price : ∀ b < 11, Step H (Event.width k) b (F b) (F (b+1)))
    (last : ∀ s i, i ≤ 65 → endPrice (Fintype.card H) c s i / c ≤ F 11 s i) :
    avg (fun a => Moment.fee Moment.width (e a + through k x hx a)) ≤
    avg e + (∑ v, x v) * (ownerNumerator (Event.width k) (Fintype.card H) (F 0) /
      (Event.width k:ℚ)^Fintype.card H) :=
  (bundle k x hx hq e he).trans (add_le_add le_rfl (wholeFront k x hx cap hc small off nz price last))
#print axioms ticketCharge
end
end Short2755.Primary.RootGame.Alias29.Reentry
