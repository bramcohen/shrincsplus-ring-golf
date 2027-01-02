import SignLogCapMomentCylinderExhaust2752
import SignLogCapMomentRootAskExhaust2752

/-! Turn an installed nondraw packet comparison into a fresh-site decoder. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open Alias29.Shortage (Ans)
open Uniform2752.Asked (calls)
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
noncomputable section

theorem physical_model_site_decode {D : Finset Query} {S : Finset D} {α V : Type}
    {i : Fin 4} (m : Message) (v : S → BitVec 256)
    (z : Unread S → BitVec 256) (prog : OracleComp HashSpec α)
    (M : RootModel Query V i) (words : Fin M.T → Ans)
    (callDomain : ∀ q ∈ calls
      (hashOf ((m, mergeCyl S v z) : Sample D)) prog, q ∈ D)
    (matched : ∀ (prefix : List (Unread S × Fin M.T)) (known : KnownAnswers) (q : Query),
      CausalOrdinalTrace prog (fun _ q => M.packetSlot words q) z
        (cylinderKnown S v) prefix known →
      nextUnread known prog = some q →
      ∃ j : Fin M.T, M.ask j words = some q) :
    PhysicalSiteDecode prog (fun _ q => M.packetSlot words q) z (cylinderKnown S v) := by
  apply physicalSiteDecode_of_static m v z prog (M.packetSlot words)
  · intro prefix known q trace next
    let h := hashOf ((m, mergeCyl S v z) : Sample D)
    have held : Cyl S v (mergeCyl S v z) :=
      (cyl_mergeCyl_iff S v v z).mpr rfl
    have seed : (cylinderKnown S v).Agrees h := cylinderKnown_agrees m S v held
    have value (r : Unread S) : h r.val.val = z r := by
      rw [show h r.val.val = (mergeCyl S v z) r.val from hashOf_mem r.val]
      rw [mergeCyl, dif_neg r.property]
    have agree : known.Agrees h := (trace.requestPrefix seed value).2.1
    exact callDomain q (nextUnread_mem_calls known h prog q agree next)
  · intro prefix known q trace next
    obtain ⟨j,asked⟩ := matched prefix known q trace next
    exact ⟨j,M.packetSlot_at words j q asked⟩
  · intro q r idx hq hr
    exact M.packetSlot_unique words q r idx hq hr

#print axioms physical_model_site_decode
end
end Alias29.U2752.LogCap.Price
