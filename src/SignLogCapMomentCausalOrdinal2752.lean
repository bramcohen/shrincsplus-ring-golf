import SignLogCapMomentNextUnread2752
import SignLogCapMomentOrdinalTape2752
import SignLogCapMomentTraceData2752

/-! The ordinal request interface reconstructed from previous answers.
See docs/reduction/SharedCausalOrdinalDriver2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 3200000

def cylinderKnown {D : Finset Query} (S : Finset D) (v : S → BitVec 256) : KnownAnswers :=
  fun q => if inD : q ∈ D then
    let inner : D := ⟨q,inD⟩
    if inS : inner ∈ S then some (v ⟨inner,inS⟩) else none
  else some 0

theorem cylinderKnown_agrees {D : Finset Query} (m : Message) (S : Finset D) (v : S → BitVec 256)
    {g : D → BitVec 256} (held : Cyl S v g) : (cylinderKnown S v).Agrees (hashOf ((m,g) : Sample D)) := by
  intro q a known
  by_cases inD : q ∈ D
  · let inner : D := ⟨q,inD⟩
    have oracle : hashOf ((m,g) : Sample D) q = g inner := hashOf_mem inner
    unfold cylinderKnown at known
    rw [dif_pos inD] at known
    split at known
    next inS => exact oracle.trans ((held ⟨inner,inS⟩).trans (Option.some.inj known))
    next => cases known
  · rw [cylinderKnown,dif_neg inD] at known
    exact (hashOf_out (x := (m,g)) inD).trans (Option.some.inj known)

def learnAnswers {α : Type} (prog : OracleComp HashSpec α) : KnownAnswers → List (BitVec 256) → Option KnownAnswers
  | known, [] => some known
  | known, a::as => (nextUnread known prog).bind fun q => learnAnswers prog (known.learn q a) as

theorem learnAnswers_append {α : Type} (prog : OracleComp HashSpec α) (known : KnownAnswers)
    (prior tail : List (BitVec 256)) :
    learnAnswers prog known (prior ++ tail) =
      (learnAnswers prog known prior).bind fun reached => learnAnswers prog reached tail := by
  induction prior generalizing known with
  | nil => rfl
  | cons a as ih =>
    cases next : nextUnread known prog with
    | none => simp [learnAnswers,next]
    | some q => simpa [learnAnswers,next] using ih (known.learn q a)

def ordinalRequest {D : Finset Query} (S : Finset D) {α I : Type}
    (prog : OracleComp HashSpec α) (site : KnownAnswers → Query → Option I)
    (initial : KnownAnswers) (_ : ℕ) (answers : List (BitVec 256)) : Option (Unread S × I) := do
  let known ← learnAnswers prog initial answers
  let q ← nextUnread known prog
  if inD : q ∈ D then
    let inner : D := ⟨q,inD⟩
    if unseen : inner ∉ S then
      let idx ← site known q
      pure (⟨inner,unseen⟩,idx)
    else none
  else none

/-- A read advances the known table by the real answer at a decoded site. -/
inductive CausalOrdinalTrace {D : Finset Query} {S : Finset D} {α I : Type}
    (prog : OracleComp HashSpec α) (site : KnownAnswers → Query → Option I)
    (z : Unread S → BitVec 256) (initial : KnownAnswers) : List (Unread S × I) → KnownAnswers → Prop
  | nil : CausalOrdinalTrace prog site z initial [] initial
  | snoc {xs : List (Unread S × I)} {current : KnownAnswers} {q : Unread S} {idx : I} :
      CausalOrdinalTrace prog site z initial xs current →
      nextUnread current prog = some q.val.val →
      site current q.val.val = some idx →
      idx ∉ xs.map Prod.snd →
      CausalOrdinalTrace prog site z initial (xs ++ [(q,idx)]) (current.learn q.val.val (z q))

namespace CausalOrdinalTrace

variable {D : Finset Query} {S : Finset D} {α I : Type} {prog : OracleComp HashSpec α}
    {site : KnownAnswers → Query → Option I} {z : Unread S → BitVec 256}
    {initial reached : KnownAnswers} {xs : List (Unread S × I)}

theorem requestPrefix {h : Hash} (trace : CausalOrdinalTrace prog site z initial xs reached)
    (agree : initial.Agrees h) (value : ∀ q : Unread S, h q.val.val = z q) :
    RequestPrefix (ordinalRequest S prog site initial) z xs ∧ reached.Agrees h ∧
      learnAnswers prog initial (xs.map (fun a => z a.1)) = some reached ∧
      (∀ q ∈ xs.map Prod.fst, ∃ a, reached q.val.val = some a) := by
  induction trace with
  | nil => exact ⟨.nil,agree,rfl,by intro q mem; cases mem⟩
  | @snoc xs known q idx _ next tagged newSite ih =>
    obtain ⟨prefix,oldAgree,replayed,defined⟩ := ih
    have spec := nextUnread_spec known h prog oldAgree
    rw [next] at spec
    obtain ⟨_,_,_,missing,_⟩ := spec
    have newQuery : q ∉ xs.map Prod.fst := by
      intro mem
      obtain ⟨a,read⟩ := defined q mem
      rw [missing] at read
      cases read
    have chosen : ordinalRequest S prog site initial xs.length (xs.map (fun a => z a.1)) = some (q,idx) := by
      simp [ordinalRequest,replayed,next,q.val.property,q.property,tagged]
    refine ⟨.snoc prefix chosen newQuery newSite,?_,?_,?_⟩
    · rw [← value q]
      exact KnownAnswers.learn_agrees oldAgree q.val.val
    · rw [List.map_append,learnAnswers_append,replayed]
      simp [learnAnswers,next]
    · intro r mem
      by_cases same : r.val.val = q.val.val
      · exact ⟨z q,by rw [KnownAnswers.learn,same,Function.update_self]⟩
      · rw [KnownAnswers.learn,Function.update_of_ne same]
        rw [List.map_append,List.mem_append] at mem
        rcases mem with old | new
        · exact defined r old
        · have eq : r = q := List.mem_singleton.mp new
          exact (same (congrArg (fun e : Unread S => e.val.val) eq)).elim

theorem cylinder_exchange [DecidableEq I] (m : Message) (v : S → BitVec 256)
    (trace : CausalOrdinalTrace prog site z (cylinderKnown S v) xs reached) (base : I → BitVec 256)
    {T : ℕ} (enough : xs.length ≤ T) {pair : Unread S × I} (member : pair ∈ xs) :
    (ordinalCouple (ordinalRequest S prog site (cylinderKnown S v)) T (z,base)).2 pair.2 =
      hashOf ((m,mergeCyl S v z) : Sample D) pair.1.val.val := by
  let g := mergeCyl S v z
  have held : Cyl S v g := (cyl_mergeCyl_iff S v v z).mpr rfl
  have actual (q : Unread S) : hashOf ((m,g) : Sample D) q.val.val = z q := by
    rw [hashOf_mem q.val]
    change mergeCyl S v z q.val = z q
    rw [mergeCyl,dif_neg q.property]
  have prefix := (trace.requestPrefix (cylinderKnown_agrees m S v held) actual).1
  exact (prefix.exchanged base enough member).1.trans (actual pair.1).symm

end CausalOrdinalTrace

#print axioms cylinderKnown_agrees
#print axioms learnAnswers_append
#print axioms CausalOrdinalTrace.requestPrefix
#print axioms CausalOrdinalTrace.cylinder_exchange

end
end Alias29.U2752.LogCap.Price
