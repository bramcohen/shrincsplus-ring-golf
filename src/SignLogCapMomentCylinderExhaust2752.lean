import SignLogCapMomentCausalTraceSupport2752

/-! Exhaust a cylinder's actual first reads once its physical sites are decoded. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open Uniform2752.Asked (calls)
open Classical
set_option autoImplicit false
noncomputable section

/-- The physical packet-to-site identification still needed by the trace proof. -/
def PhysicalSiteDecode {D : Finset Query} {S : Finset D} {α I : Type}
    (prog : OracleComp HashSpec α) (site : KnownAnswers → Query → Option I)
    (z : Unread S → BitVec 256) (initial : KnownAnswers) : Prop :=
  ∀ (prefix : List (Unread S × I)) (known : KnownAnswers) (q : Query),
    CausalOrdinalTrace prog site z initial prefix known →
    nextUnread known prog = some q →
    ∃ (r : Unread S) (idx : I), r.val.val = q ∧
      site known q = some idx ∧ idx ∉ prefix.map Prod.snd

theorem cylinder_ordinal_complete {D : Finset Query} {S : Finset D} {α I : Type}
    (m : Message) (v : S → BitVec 256) (z : Unread S → BitVec 256)
    (prog : OracleComp HashSpec α) (site : KnownAnswers → Query → Option I)
    (decode : PhysicalSiteDecode prog site z (cylinderKnown S v)) :
    let h := hashOf ((m, mergeCyl S v z) : Sample D)
    ∃ (order : List (Unread S × I)) (known : KnownAnswers),
      CausalOrdinalTrace prog site z (cylinderKnown S v) order known ∧
      nextUnread known prog = none ∧
      order.map (fun p => p.1.val.val) =
        freshRequests h (cylinderKnown S v) (calls h prog) ∧
      order.length ≤ (calls h prog).length := by
  intro h
  let g := mergeCyl S v z
  have held : Cyl S v g := (cyl_mergeCyl_iff S v v z).mpr rfl
  have seed : (cylinderKnown S v).Agrees h := cylinderKnown_agrees m S v held
  have value (r : Unread S) : h r.val.val = z r := by
    rw [show h r.val.val = g r.val from hashOf_mem r.val]
    unfold g
    rw [mergeCyl, dif_neg r.property]
  exact CausalOrdinalTrace.complete seed value decode

#print axioms cylinder_ordinal_complete
end
end Alias29.U2752.LogCap.Price
