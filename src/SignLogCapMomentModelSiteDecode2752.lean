import SignLogCapMomentCylinderExhaust2752
import SignLogCapMomentRootAskExhaust2752

/-! Turn an installed nondraw packet comparison into a fresh-site decoder. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open Alias29.Shortage (Ans)
open Uniform2752.GiveUp.LogRows.Orders
set_option autoImplicit false
noncomputable section

theorem physical_model_site_decode {D : Finset Query} {S : Finset D} {α V : Type}
    {i : Fin 4} (m : Message) (v : S → BitVec 256)
    (z : Unread S → BitVec 256) (prog : OracleComp HashSpec α)
    (M : RootModel Query V i) (words : Fin M.T → Ans)
    (inDomain : ∀ (prefix : List (Unread S × Fin M.T)) (known : KnownAnswers) (q : Query),
      CausalOrdinalTrace prog (fun _ q => M.packetSlot words q) z
        (cylinderKnown S v) prefix known →
      nextUnread known prog = some q → q ∈ D)
    (matched : ∀ (prefix : List (Unread S × Fin M.T)) (known : KnownAnswers) (q : Query),
      CausalOrdinalTrace prog (fun _ q => M.packetSlot words q) z
        (cylinderKnown S v) prefix known →
      nextUnread known prog = some q →
      ∃ j : Fin M.T, M.ask j words = some q) :
    PhysicalSiteDecode prog (fun _ q => M.packetSlot words q) z (cylinderKnown S v) := by
  apply physicalSiteDecode_of_static m v z prog (M.packetSlot words)
  · exact inDomain
  · intro prefix known q trace next
    obtain ⟨j,asked⟩ := matched prefix known q trace next
    exact ⟨j,M.packetSlot_at words j q asked⟩
  · intro q r idx hq hr
    exact M.packetSlot_unique words q r idx hq hr

#print axioms physical_model_site_decode
end
end Alias29.U2752.LogCap.Price
