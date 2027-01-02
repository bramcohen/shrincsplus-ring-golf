import SignLogCapMomentCausalOrdinal2752

/-! Known-answer invariants needed to decode a physical first read. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open Uniform2752.Asked (calls)
set_option autoImplicit false
noncomputable section

theorem nextUnread_mem_calls {α : Type} (known : KnownAnswers) (h : Hash)
    (prog : OracleComp HashSpec α) (q : Query)
    (agree : known.Agrees h) (next : nextUnread known prog = some q) :
    q ∈ calls h prog := by
  have spec := nextUnread_spec known h prog agree
  rw [next] at spec
  obtain ⟨pre, tail, split, _, _⟩ := spec
  rw [split]
  simp

theorem nextUnread_missing {α : Type} (known : KnownAnswers) (h : Hash)
    (prog : OracleComp HashSpec α) (q : Query)
    (agree : known.Agrees h) (next : nextUnread known prog = some q) :
    known q = none := by
  have spec := nextUnread_spec known h prog agree
  rw [next] at spec
  obtain ⟨_, _, _, missing, _⟩ := spec
  exact missing

theorem CausalOrdinalTrace.initial_known
    {D : Finset Query} {S : Finset D} {α I : Type}
    {prog : OracleComp HashSpec α} {site : KnownAnswers → Query → Option I}
    {z : Unread S → BitVec 256} {initial reached : KnownAnswers}
    {xs : List (Unread S × I)} {h : Hash}
    (trace : CausalOrdinalTrace prog site z initial xs reached)
    (seed : initial.Agrees h) (value : ∀ r : Unread S, h r.val.val = z r)
    (q : Query) (a : BitVec 256) (saved : initial q = some a) :
    reached q = some a := by
  induction trace with
  | nil => exact saved
  | @snoc xs current r idx prior next tag fresh ih =>
    have held : current q = some a := ih
    have agree : current.Agrees h := (prior.requestPrefix seed value).2.1
    have missing : current r.val.val = none :=
      nextUnread_missing current h prog r.val.val agree next
    have distinct : q ≠ r.val.val := by
      intro eq
      rw [← eq, held] at missing
      cases missing
    change (current.learn r.val.val (z r)) q = some a
    rw [KnownAnswers.learn, Function.update_of_ne distinct]
    exact held

theorem CausalOrdinalTrace.next_unread_outside
    {D : Finset Query} {S : Finset D} {α I : Type}
    {prog : OracleComp HashSpec α} {site : KnownAnswers → Query → Option I}
    {z : Unread S → BitVec 256} {v : S → BitVec 256}
    {xs : List (Unread S × I)} {reached : KnownAnswers} {h : Hash}
    (trace : CausalOrdinalTrace prog site z (cylinderKnown S v) xs reached)
    (seed : (cylinderKnown S v).Agrees h)
    (value : ∀ r : Unread S, h r.val.val = z r)
    (q : Query) (next : nextUnread reached prog = some q) (inD : q ∈ D) :
    (⟨q, inD⟩ : D) ∉ S := by
  intro inS
  have saved : cylinderKnown S v q = some (v ⟨⟨q, inD⟩, inS⟩) := by
    simp [cylinderKnown, inD, inS]
  have stable := trace.initial_known seed value q (v ⟨⟨q, inD⟩, inS⟩) saved
  have agree : reached.Agrees h := (trace.requestPrefix seed value).2.1
  have missing : reached q = none := nextUnread_missing reached h prog q agree next
  rw [stable] at missing
  cases missing

theorem CausalOrdinalTrace.fresh_site_of_stable
    {D : Finset Query} {S : Finset D} {α I : Type}
    {prog : OracleComp HashSpec α} {site : KnownAnswers → Query → Option I}
    {z : Unread S → BitVec 256} {initial reached : KnownAnswers}
    {xs : List (Unread S × I)} {h : Hash}
    (trace : CausalOrdinalTrace prog site z initial xs reached)
    (seed : initial.Agrees h) (value : ∀ r : Unread S, h r.val.val = z r)
    (q : Query) (idx : I) (next : nextUnread reached prog = some q)
    (tag : site reached q = some idx)
    (stable : ∀ p ∈ xs, site reached p.1.val.val = some p.2)
    (unique : ∀ r s, site reached r = some idx → site reached s = some idx → r = s) :
    idx ∉ xs.map Prod.snd := by
  intro seen
  obtain ⟨p, hp, eq⟩ := List.mem_map.mp seen
  have tagPast : site reached p.1.val.val = some idx := by
    simpa only [eq] using stable p hp
  have same : q = p.1.val.val := unique q p.1.val.val tag tagPast
  have info := trace.requestPrefix seed value
  have earlier : p.1 ∈ xs.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
  obtain ⟨a, known⟩ := info.2.2.2 p.1 earlier
  have missing : reached q = none := nextUnread_missing reached h prog q info.2.1 next
  rw [same, known] at missing
  cases missing

/-- A packet-only site map keeps every old trace label at later known tables. -/
theorem CausalOrdinalTrace.static_site_stable
    {D : Finset Query} {S : Finset D} {α I : Type}
    {prog : OracleComp HashSpec α} {fixed : Query → Option I}
    {z : Unread S → BitVec 256} {initial reached : KnownAnswers}
    {xs : List (Unread S × I)}
    (trace : CausalOrdinalTrace prog (fun _ q => fixed q) z initial xs reached) :
    ∀ p ∈ xs, fixed p.1.val.val = some p.2 := by
  induction trace with
  | nil => intro p hp; simp at hp
  | @snoc ys current r idx prior next tag fresh ih =>
    intro p hp
    have split : p ∈ ys ∨ p = (r,idx) := by
      simpa only [List.mem_append,List.mem_singleton] using hp
    rcases split with old | newest
    · exact ih p old
    · subst p
      exact tag

#print axioms nextUnread_mem_calls
#print axioms nextUnread_missing
#print axioms CausalOrdinalTrace.initial_known
#print axioms CausalOrdinalTrace.next_unread_outside
#print axioms CausalOrdinalTrace.fresh_site_of_stable
#print axioms CausalOrdinalTrace.static_site_stable
end
end Alias29.U2752.LogCap.Price
