import R9aWitness2752

/-! See R9aIndexed2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Reader.Replay
open Alias29.Shortage (Ans)
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1500000

open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Uniform2752.Digest (Place Mark pick)
open Uniform2752.SignRows (Stages AddressStages)
open Scan.TargetStages (S visit model launch ownerStart Covers C R)
variable {sk : SecretKey} {m : Message} {h : Hash} {p : Place}
  {sa : Salt} {a : BitVec 256} {retained : Place → Bool} {mark : Mark}

open ShrincsGolf.Riscv
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.PhysSelect (addrEq)
open Uniform2752.GiveUp.Phys (ReplayFacts)
variable {word : ℕ → BitVec 256} {salt : ℕ → Salt} {active : ℕ → Prop}

def localModel (sk : SecretKey) (m : Message) (τ : Place → Salt × BitVec 256) :
    AddressStages ℕ Unit :=
  { model sk m with owner := fun _ _ v => (model sk m).owner (τ v).1 (τ v).2 v }

theorem localReplay {D : Finset Query} (sk : SecretKey) (m : Message)
    (τ : Place → Salt × BitVec 256) (s : MachineState) (cover : Covers D) :
    ReplayFacts s (localModel sk m τ).visit (localModel sk m τ).S (C s D) (R D) := by
  have reg := Scan.TargetStages.regions sk m s cover
  exact (localModel sk m τ).replay s _ _
    ⟨reg.top,reg.middle,reg.bottom,reg.noMsgC,reg.noMsgR⟩

theorem localOwner (sk : SecretKey) (m : Message) (τ : Place → Salt × BitVec 256)
    (h : Hash) (retained : Place → Bool) :
    Owner (localModel sk m τ).S h retained :=
  fun _ _ _ _ _ _ _ _ present => present

theorem localVisit (sk : SecretKey) (m : Message) (τ : Place → Salt × BitVec 256)
    (sa : Salt) (a : BitVec 256) (p : Place) :
    (localModel sk m τ).visit sa a p = visit sk m (τ p).1 (τ p).2 p := rfl

theorem Indexed.excludes (rows : Indexed sk m mark h retained word salt active)
    (i : ℕ) (on : active i) (p : Place) (f : Stage) (hit : pick mark (word i) = some p)
    (fail : ∃ v, pick mark (word i) = some v ∧
      evalWithAnswerFn h (visit sk m (salt i) (word i) v) = Sum.inl f) :
    ∀ v, addrEq f v p → retained v = false := by
  obtain ⟨q,hq,stop⟩ := fail
  have e := Option.some.inj (hq.symm.trans hit)
  subst q
  obtain ⟨τ,here,good⟩ := rows.chooseAt i on hit
  obtain ⟨D,_,cover⟩ := Scan.TargetStages.enlarge ∅
  have rf := localReplay sk m τ (initialState sub .sign (sk,m)) cover
  have positive : ∀ v, retained v = true → ∃ t b o,
      evalWithAnswerFn h ((localModel sk m τ).visit t b v) = Sum.inr o := by
    intro v live
    refine ⟨0,0,(),?_⟩
    rw [localVisit]
    exact (good v live).2
  have out := (plan mark word salt rf (localOwner sk m τ h retained) positive).excludes i p f hit
  refine out ?_
  change ∃ v, pick mark (word i) = some v ∧
    evalWithAnswerFn h ((localModel sk m τ).visit (salt i) (word i) v) = Sum.inl f
  refine ⟨p,hit,?_⟩
  rw [localVisit,here]
  exact stop

def planOn (rows : Indexed sk m mark h retained word salt active) : Plan where
  mark := mark
  word := word
  retained := retained
  failed i f := active i ∧ ∃ p, pick mark (word i) = some p ∧
    evalWithAnswerFn h (visit sk m (salt i) (word i) p) = Sum.inl f
  excludes i p f hit fail := rows.excludes i fail.1 p f hit fail.2

def planOfIndexed (rows : Indexed sk m mark h retained word salt (fun _ => True)) : Plan where
  mark := mark
  word := word
  retained := retained
  failed i f := ∃ p, pick mark (word i) = some p ∧
    evalWithAnswerFn h (visit sk m (salt i) (word i) p) = Sum.inl f
  excludes i := rows.excludes i trivial

theorem planOfIndexed_failed (rows : Indexed sk m mark h retained word salt (fun _ => True))
    (i : ℕ) (f : Stage) :
    (planOfIndexed rows).failed i f ↔ ∃ p, pick mark (word i) = some p ∧
      evalWithAnswerFn h (visit sk m (salt i) (word i) p) = Sum.inl f := Iff.rfl

#print axioms localModel
#print axioms planOn
#print axioms planOfIndexed

#print axioms localReplay
#print axioms localOwner
#print axioms localVisit
#print axioms Indexed.excludes
#print axioms planOfIndexed_failed
end Alias29.U2752.SignerLog.Reader.Replay
end
