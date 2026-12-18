import Uniform2754OrdinaryHistoryProbeSignedObserve
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {w a b : Path} {c f : PhysicalRanks.Column} {r : Atom (entire w)}

theorem present (e : report (entire w) a c = some r) :
    Seen w (completePath a c) r.1.val := by
  have p := (active e).1
  exact ⟨entireFront w _ r.1.property,(extSite _ _ (by omega)).trans p⟩

theorem agreesDir (e : report (entire w) a c = some r)
    (g : report (entire w) b f = some r) {t : ℕ} (lo : 36+r.1.val.1.val ≤ t ∨ 44≤t) :
    (completePath a c).dir t = (completePath b f).dir t := by
  have col := (active e).2.1.trans (active g).2.1.symm
  by_cases h : t<44
  · let i : Fin (8-r.1.val.1.val) := ⟨t-(36+r.1.val.1.val),by omega⟩
    have eq := congrFun ((active e).2.2.trans (active g).2.2.symm) i
    simp only [tailBits,i,Nat.add_sub_of_le (show 36+r.1.val.1.val ≤ t by omega)] at eq
    simp only [completePath,if_pos h,eq]
  simp only [completePath,if_neg h,col]

theorem agreesSite (e : report (entire w) a c = some r)
    (g : report (entire w) b f = some r) {t : ℕ} (lo : 36+r.1.val.1.val ≤ t) :
    (completePath a c).site t = (completePath b f).site t := by
  induction lo with
  | refl => exact (present e).2.trans (present g).2.symm
  | step h ih => rw [Path.follows,Path.follows,ih,agreesDir e g (Or.inl h)]

theorem agreesEnd (e : report (entire w) a c = some r)
    (g : report (entire w) b f = some r) (word : PhysicalRanks.Column → GuardWord) :
    endAt (completePath a c) (word c) = endAt (completePath b f) (word f) := by
  have t := agreesSite e g (t:=45) (by omega)
  rw [show 45=44+1 by rfl,(completePath a c).follows 44,(completePath b f).follows 44,agreesDir e g (Or.inr le_rfl)] at t
  have site := singleStep t
  have col := (active e).2.1.trans (active g).2.1.symm
  rw [endAt,endAt,site,agreesDir e g (Or.inr le_rfl),agreesDir e g (Or.inr (by decide : 44≤45)),col]
#print axioms agreesEnd
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
