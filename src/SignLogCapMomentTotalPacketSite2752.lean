import SignLogCapMomentCombinedPacketSite2752
import SignLogCapMomentCylinderExhaust2752

/-! Assign unmatched physical packets their own static auxiliary sites. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open Alias29.Shortage (Ans)
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.LogHeap.Logical (Inputs)
open Alias29.U2752.LogHeap.Logical.Upper (load layerNumber)
open Uniform2752.Digest (Place)
open Uniform2752.Asked (calls)
open Uniform2752.GiveUp.LogRows.Orders
open UpperModel (Atom model number)
set_option autoImplicit false
noncomputable section

def totalInstalledPacketSite (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (q : Query) :
    Option ((Fin (model (layerNumber l) (number (layerNumber l))).T ⊕ Index) ⊕ Query) :=
  some (match installedPacketSite l I p words q with
    | some site => .inl site
    | none => .inr q)

theorem totalInstalledPacketSite_unique (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (q r : Query)
    (site : (Fin (model (layerNumber l) (number (layerNumber l))).T ⊕ Index) ⊕ Query)
    (hq : totalInstalledPacketSite l I p words q = some site)
    (hr : totalInstalledPacketSite l I p words r = some site) : q = r := by
  unfold totalInstalledPacketSite at hq hr
  have same := (Option.some.inj hq).trans (Option.some.inj hr).symm
  cases left : installedPacketSite l I p words q with
  | none =>
    cases right : installedPacketSite l I p words r with
    | none => simpa [left,right] using same
    | some j => simp [left,right] at same
  | some i =>
    cases right : installedPacketSite l I p words r with
    | none => simp [left,right] at same
    | some j =>
      have equal : i = j := by simpa [left,right] using same
      subst j
      exact installedPacketSite_unique l I p words q r i left right

theorem totalInstalledPacketSite_data_at (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (j : Fin (model (layerNumber l) (number (layerNumber l))).T) (q : Query)
    (asked : ((model (layerNumber l) (number (layerNumber l))).ask j words).map
      (Atom.query (load I) (layerNumber l) p) = some q) :
    totalInstalledPacketSite l I p words q = some (.inl (.inl j)) := by
  simp [totalInstalledPacketSite,installedPacketSite_data_at l I p words j q asked]

theorem totalInstalledPacketSite_offer_at (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (x : Index) :
    totalInstalledPacketSite l I p words (completedOfferPacket l p x) =
      some (.inl (.inr x)) := by
  simp [totalInstalledPacketSite,installedPacketSite_offer_at l I p words x]

theorem physical_total_installed_site_decode {D : Finset Query} {S : Finset D} {α : Type}
    (m : Message) (v : S → BitVec 256) (z : Unread S → BitVec 256)
    (prog : OracleComp HashSpec α) (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (callDomain : ∀ q ∈ calls
      (hashOf ((m, mergeCyl S v z) : Sample D)) prog, q ∈ D) :
    PhysicalSiteDecode prog (fun _ q => totalInstalledPacketSite l I p words q)
      z (cylinderKnown S v) := by
  apply physicalSiteDecode_of_static m v z prog (totalInstalledPacketSite l I p words)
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
    exact ⟨_,rfl⟩
  · intro q r idx hq hr
    exact totalInstalledPacketSite_unique l I p words q r idx hq hr

theorem cylinder_total_installed_trace_complete {D : Finset Query} {S : Finset D} {α : Type}
    (m : Message) (v : S → BitVec 256) (z : Unread S → BitVec 256)
    (prog : OracleComp HashSpec α) (l : Layer) (I : Inputs) (p : Place)
    (words : Fin (model (layerNumber l) (number (layerNumber l))).T → Ans)
    (callDomain : ∀ q ∈ calls
      (hashOf ((m, mergeCyl S v z) : Sample D)) prog, q ∈ D) :
    let h := hashOf ((m, mergeCyl S v z) : Sample D)
    ∃ (order : List (Unread S ×
        ((Fin (model (layerNumber l) (number (layerNumber l))).T ⊕ Index) ⊕ Query)))
      (known : KnownAnswers),
      CausalOrdinalTrace prog (fun _ q => totalInstalledPacketSite l I p words q)
        z (cylinderKnown S v) order known ∧
      nextUnread known prog = none ∧
      order.map (fun item => item.1.val.val) =
        freshRequests h (cylinderKnown S v) (calls h prog) ∧
      order.length ≤ (calls h prog).length :=
  cylinder_ordinal_complete m v z prog
    (fun _ q => totalInstalledPacketSite l I p words q)
    (physical_total_installed_site_decode m v z prog l I p words callDomain)

#print axioms totalInstalledPacketSite_unique
#print axioms totalInstalledPacketSite_data_at
#print axioms totalInstalledPacketSite_offer_at
#print axioms physical_total_installed_site_decode
#print axioms cylinder_total_installed_trace_complete
end
end Alias29.U2752.LogCap.Price
