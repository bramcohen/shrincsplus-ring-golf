import Alias29PinLongBill
import Alias29PinEndFresh
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Finset Paired
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 7500
variable {X : Type} {p : X → Path} {S T : Finset X} {M : ℚ} {r : Run} {a w : Path}
    {u : ℕ} {key : X → Fin u} {g : Status}
def ordinaryFee (u : ℕ) (g : Status) (r : Run) : ℚ :=
  (if r.toll=1 then startPin u 9 (36+r.first8) g else 1) / 2^(r.finalBit8-r.first8)
theorem center8 (e : Models8 a w r) :
    a.site 36=w.site 36 ↔ (r.atSlot 0).central=true := by
  rw [← e.2 0 (by decide),sameCenter]
theorem silent8 (e : Models8 a w r) (h : Models8 a w .dark) : r=.dark := by
  by_contra d
  obtain ⟨_,l,u⟩ := Run.span8 e.1 d
  have v := l.trans_le u
  exact Run.definite8 e.1 le_rfl l ((e.2 _ v).symm.trans (h.2 _ v))
theorem ordinaryCount (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w S 9 M g) (sub : T ⊆ S) (h : r.valid8)
    (fits : (r.atSlot 0).central=g.live)
    (m : ∀ x ∈ T, Models8 (p x) w r) :
    (T.card:ℚ) ≤ M * ordinaryFee u g r := by
  rw [ordinaryFee,←mul_div_assoc]
  split
  · rename_i e
    exact longArrive hw old sub h e m
  rename_i e
  rw [mul_one]
  cases r with
  | dark =>
    simpa [Run.first8,Run.finalBit8] using
      (Nat.cast_le.mpr (card_le_card sub) : (T.card:ℚ) ≤ S.card).trans (Paired.totalHistory hu hw old)
  | initial j =>
    have c : (Run.atSlot (.initial j) 0).central=true := by
      cases j <;> simp [Run.atSlot,Event.central]
    rw [c] at fits
    have f : g=.centered := by cases g <;> first | rfl | contradiction
    subst g
    exact longInitial old sub h m
  | _ => exact (e rfl).elim
#print axioms ordinaryCount
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
