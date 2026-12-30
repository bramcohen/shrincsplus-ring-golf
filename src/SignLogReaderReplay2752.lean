import SignLogReaderWinner2752

/-! Transport upper flags at the correct incoming operand, then
use the separate owner presence law. See SignLogReaderJoint2752. -/
namespace Alias29.U2752.SignerLog.Reader.CapReplay
open ShrincsGolf OracleComp OracleSpec RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Uniform2752.GiveUp.Phys
open Uniform2752.SignRows (Stages Shares shares_up)
open Uniform2752.PhysSelect (addrEq)
open Uniform2754.Calls.Digest (Stage)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 10000

variable {O Out : Type} {D : Finset Query} {st : MachineState} {mark : Mark}
  {visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
  {S : Salt → BitVec 256 → Stages O Out} {C : Set D} {R : Nat → Place → Set D}
  {m : Message} {base : Salt} {h : Hash} {fs : History Place}
  {sa sb : Salt} {a b : BitVec 256} {p q : Place} {s : Stage}

theorem flags {T : Stages O Out} {o : Out} (ok : T.outcome h p = .inr o) :
    (T.r3 h p).2.1 = true ∧ (T.r2 h p).2.1 = true ∧ (T.r1 h p).2.1 = true ∧
    (T.r0 h p).2.isSome = true := by
  unfold Stages.outcome at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  exact ⟨by assumption,by assumption,by assumption,by simp_all⟩

theorem failed {T : Stages O Out} (bad : T.outcome h q = .inl s) :
    (match s with
    | .third => (T.r3 h q).2.1
    | .second => (T.r2 h q).2.1
    | .first => (T.r1 h q).2.1
    | .owner => (T.r0 h q).2.isSome) = false := by
  unfold Stages.outcome at bad
  split at bad
  · split at bad
    · split at bad
      · split at bad
        · contradiction
        · cases bad
          simp_all
      · cases bad
        simp_all
    · cases bad
      simp_all
  · cases bad
    simp_all

variable (rf : ReplayFacts st visit S C R)
  (owner : ∀ sa a sb b p,
    ((S sa a).r0 h p).2.isSome = ((S sb b).r0 h p).2.isSome)

include rf in
theorem apartAt {out : Out}
    (own : s = .owner → False) (hit : (S sa a).outcome h p = .inr out)
    (miss : (S sb b).outcome h q = .inl s) (same : addrEq s p q) : False := by
  obtain ⟨f3,f2,f1,_⟩ := flags hit
  have no := failed miss
  cases s with
  | third =>
    have e : ((S sa a).r3 h p).2.1 = ((S sb b).r3 h q).2.1 :=
      rf.ok3 sa a sb b p q same h
    exact (show true ≠ false by decide) (f3.symm.trans (e.trans no))
  | second =>
    have c : ((S sa a).r3 h p).2.2 = ((S sb b).r3 h q).2.2 :=
      rf.carry3 sa a sb b p q same h
    unfold Stages.r2 at f2
    rw [c,rf.ok2 sa a sb b p q same h] at f2
    exact (show true ≠ false by decide) (f2.symm.trans no)
  | first =>
    have high : Shares 2 p q := shares_up (k := 1) same (by decide)
    have c : ((S sa a).r3 h p).2.2 = ((S sb b).r3 h q).2.2 :=
      rf.carry3 sa a sb b p q high h
    have d : ((S sa a).r2 h p).2.2 = ((S sb b).r2 h q).2.2 := by
      unfold Stages.r2
      rw [c,rf.carry2 sa a sb b p q same h]
    unfold Stages.r1 at f1
    rw [d,rf.ok1 sa a sb b p q same h] at f1
    exact (show true ≠ false by decide) (f1.symm.trans no)
  | owner => exact own rfl

include rf owner in
theorem apart {out : Out} (hit : (S sa a).outcome h p = .inr out)
    (miss : (S sb b).outcome h q = .inl s) (same : addrEq s p q) : False := by
  apply apartAt rf _ hit miss same
  intro own
  subst s
  change p = q at same
  subst q
  exact (show true ≠ false by decide)
    ((flags hit).2.2.2.symm.trans ((owner sa a sb b p).trans (failed miss)))

include rf owner in
theorem Prefix.off {i j : Nat} (pre : Prefix mark visit m base h i j fs)
    (keep : Place → Bool)
    (live : ∀ p, keep p = true → ∃ sa a out, (S sa a).outcome h p = .inr out) :
    ∀ f ∈ fs, ∀ p, addrEq f.2 p f.1 → keep p = false := by
  intro f mem p same
  obtain ⟨u,_,_,bad,_⟩ := pre.source f mem
  rw [result,rf.compose,Stages.compose_eval] at bad
  cases e : keep p with
  | false => rfl
  | true =>
    obtain ⟨sa,a,out,ok⟩ := live p e
    exact (apart rf owner ok bad same).elim

include rf in
theorem Prefix.offAt {i j : Nat} (pre : Prefix mark visit m base h i j fs)
    (keep : Place → Bool)
    (live : ∀ p, keep p = true → ∃ sa a out, (S sa a).outcome h p = .inr out)
    (picked : ∀ u < i, ∀ p, Uniform2752.Digest.pick mark (raw m base h u) = some p →
      keep p = true → ∃ out, result visit m base h u p = .inr out) :
    ∀ f ∈ fs, ∀ p, addrEq f.2 p f.1 → keep p = false := by
  rintro ⟨q,s⟩ mem p same
  obtain ⟨u,lt,sel,bad,_⟩ := pre.source (q,s) mem
  cases e : keep p with
  | false => rfl
  | true =>
    obtain ⟨sa,a,out,ok⟩ := live p e
    have ne : s = .owner → False := by
      intro eq
      subst s
      change p = q at same
      subst p
      obtain ⟨o,yes⟩ := picked u lt q sel e
      cases bad.symm.trans yes
    rw [result,rf.compose,Stages.compose_eval] at bad
    exact (apartAt rf ne ok bad same).elim

#print axioms Prefix.offAt
#print axioms apart
#print axioms Prefix.off
end
end Alias29.U2752.SignerLog.Reader.CapReplay
