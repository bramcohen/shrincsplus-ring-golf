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

/-- The physical decoder can be supplied by a domain proof, an installed
packet/site map, and stability and uniqueness of that map on reached tables.
Freshness then follows from the known-answer trace rather than being assumed. -/
theorem physicalSiteDecode_of_stable {D : Finset Query} {S : Finset D} {α I : Type}
    (m : Message) (v : S → BitVec 256) (z : Unread S → BitVec 256)
    (prog : OracleComp HashSpec α) (site : KnownAnswers → Query → Option I)
    (inDomain : ∀ (prefix : List (Unread S × I)) (known : KnownAnswers) (q : Query),
      CausalOrdinalTrace prog site z (cylinderKnown S v) prefix known →
      nextUnread known prog = some q → q ∈ D)
    (tag : ∀ (prefix : List (Unread S × I)) (known : KnownAnswers) (q : Query),
      CausalOrdinalTrace prog site z (cylinderKnown S v) prefix known →
      nextUnread known prog = some q → ∃ idx, site known q = some idx)
    (stable : ∀ (prefix : List (Unread S × I)) (known : KnownAnswers),
      CausalOrdinalTrace prog site z (cylinderKnown S v) prefix known →
      ∀ p ∈ prefix, site known p.1.val.val = some p.2)
    (unique : ∀ (known : KnownAnswers) (q r : Query) (idx : I),
      site known q = some idx → site known r = some idx → q = r) :
    PhysicalSiteDecode prog site z (cylinderKnown S v) := by
  intro prefix known q trace next
  let h := hashOf ((m, mergeCyl S v z) : Sample D)
  have held : Cyl S v (mergeCyl S v z) :=
    (cyl_mergeCyl_iff S v v z).mpr rfl
  have seed : (cylinderKnown S v).Agrees h := cylinderKnown_agrees m S v held
  have value (r : Unread S) : h r.val.val = z r := by
    rw [show h r.val.val = (mergeCyl S v z) r.val from hashOf_mem r.val]
    rw [mergeCyl, dif_neg r.property]
  have inD := inDomain prefix known q trace next
  have outside := trace.next_unread_outside seed value q next inD
  let unread : Unread S := ⟨⟨q,inD⟩,outside⟩
  obtain ⟨idx, tagged⟩ := tag prefix known q trace next
  have fresh := trace.fresh_site_of_stable seed value q idx next tagged
    (stable prefix known trace) (fun r s hr hs => unique known r s idx hr hs)
  exact ⟨unread,idx,rfl,tagged,fresh⟩

/-- For a fixed packet-to-site map the trace itself supplies stability. -/
theorem physicalSiteDecode_of_static {D : Finset Query} {S : Finset D} {α I : Type}
    (m : Message) (v : S → BitVec 256) (z : Unread S → BitVec 256)
    (prog : OracleComp HashSpec α) (fixed : Query → Option I)
    (inDomain : ∀ (prefix : List (Unread S × I)) (known : KnownAnswers) (q : Query),
      CausalOrdinalTrace prog (fun _ q => fixed q) z (cylinderKnown S v) prefix known →
      nextUnread known prog = some q → q ∈ D)
    (tag : ∀ (prefix : List (Unread S × I)) (known : KnownAnswers) (q : Query),
      CausalOrdinalTrace prog (fun _ q => fixed q) z (cylinderKnown S v) prefix known →
      nextUnread known prog = some q → ∃ idx, fixed q = some idx)
    (unique : ∀ (q r : Query) (idx : I),
      fixed q = some idx → fixed r = some idx → q = r) :
    PhysicalSiteDecode prog (fun _ q => fixed q) z (cylinderKnown S v) := by
  apply physicalSiteDecode_of_stable m v z prog (fun _ q => fixed q)
  · exact inDomain
  · exact tag
  · intro prefix known trace p hp
    exact trace.static_site_stable p hp
  · intro known q r idx
    exact unique q r idx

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
#print axioms physicalSiteDecode_of_stable
#print axioms physicalSiteDecode_of_static
end
end Alias29.U2752.LogCap.Price
