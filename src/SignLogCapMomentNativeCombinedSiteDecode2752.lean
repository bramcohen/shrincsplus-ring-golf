import SignLogCapMomentCombinedSiteDecode2752
import SignLogCapMomentNativeFirstRead2752

/-! Reduce the native first-read site decoder to a reachable packet classification. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Shortage (Ans)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LogHeap.Logical (Inputs)
open Alias29.U2752.LogHeap.Logical.Upper (load layerNumber)
open Uniform2752.Digest (Place)
open Uniform2752.Asked (calls)
open Uniform2752.GiveUp.LogRows.Orders
open UpperModel (Atom model number)
open KeygenPath (selfRunUntil)
set_option autoImplicit false
noncomputable section

theorem physical_combined_native_site_decode
    {D : Finset Query} {S : Finset D}
    (m : Message) (v : S → BitVec 256) (z : Unread S → BitVec 256)
    (im : Image) (stop : MachineState → Prop) (k : ℕ) (s : MachineState)
    (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (callDomain : ∀ q ∈ calls
      (hashOf ((m, mergeCyl S v z) : Sample D)) (selfRunUntil im stop k s), q ∈ D)
    (nativeMatch : ∀ (u : MachineState) (q : Query),
      (∃ j < k,
        (evalWithAnswerFn (hashOf ((m, mergeCyl S v z) : Sample D))
          (execute im j s)).exit = .unfinished ∧
        (evalWithAnswerFn (hashOf ((m, mergeCyl S v z) : Sample D))
          (execute im j s)).state = u ∧
        Issued.QueryAt im q u ∧ ¬ stop u) →
      (∃ j : Fin (model (layerNumber l) (number (layerNumber l))).T,
        ((model (layerNumber l) (number (layerNumber l))).ask j words).map
          (Atom.query (load I) (layerNumber l) p) = some q) ∨
      (∃ x : Index, completedOfferPacket l p x = q)) :
    PhysicalSiteDecode (selfRunUntil im stop k s)
      (fun _ q => installedPacketSite l I p words q) z (cylinderKnown S v) := by
  apply physical_combined_site_decode m v z (selfRunUntil im stop k s)
    l I p words callDomain
  intro prefix known q trace next
  let h := hashOf ((m, mergeCyl S v z) : Sample D)
  have held : Cyl S v (mergeCyl S v z) :=
    (cyl_mergeCyl_iff S v v z).mpr rfl
  have seed : (cylinderKnown S v).Agrees h := cylinderKnown_agrees m S v held
  have value (r : Unread S) : h r.val.val = z r := by
    rw [show h r.val.val = (mergeCyl S v z) r.val from hashOf_mem r.val]
    rw [mergeCyl, dif_neg r.property]
  have agree : known.Agrees h := (trace.requestPrefix seed value).2.1
  obtain ⟨u, _, j, small, live, state, issued, active⟩ :=
    nextUnread_native_physical im stop known h agree k s q next
  exact nativeMatch u q ⟨j,small,live,state,issued,active⟩

#print axioms physical_combined_native_site_decode
end
end Alias29.U2752.LogCap.Price
