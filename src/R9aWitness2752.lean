import R9aOwner2752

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

def Witness (sk : SecretKey) (m : Message) (mark : Mark) (h : Hash)
    (p : Place) (t : Salt × BitVec 256) : Prop :=
  pick mark t.2 = some p ∧ evalWithAnswerFn h (visit sk m t.1 t.2 p) = Sum.inr ()

structure Indexed (sk : SecretKey) (m : Message) (mark : Mark) (h : Hash)
    (retained : Place → Bool) (word : ℕ → BitVec 256) (salt : ℕ → Salt)
    (active : ℕ → Prop) : Prop where
  witness : ∀ v, retained v = true → ∃ t, Witness sk m mark h v t
  transfer : ∀ i, active i → ∀ v, retained v = true → pick mark (word i) = some v →
    ∀ t, Witness sk m mark h v t → ((S sk m t.1 t.2).r0 h v).2.isSome = true →
      ((S sk m (salt i) (word i)).r0 h v).2.isSome = true

theorem Indexed.tested (rows : Indexed sk m mark h retained word salt active)
    (i : ℕ) (on : active i) (hit : pick mark (word i) = some p) (live : retained p = true) :
    Witness sk m mark h p (salt i,word i) := by
  obtain ⟨t,ticket⟩ := rows.witness p live
  have wins := ticket.2
  rw [Scan.TargetStages.compose,Stages.compose_eval] at wins
  obtain ⟨up,present⟩ := success wins
  have pass : Passed (S sk m (salt i) (word i)) h p := up
  have ok := rows.transfer i on p live hit t ticket present
  refine ⟨hit,?_⟩
  change evalWithAnswerFn h (visit sk m (salt i) (word i) p) = Sum.inr ()
  rw [Scan.TargetStages.compose,Stages.compose_eval,Stages.outcome,
    if_pos pass.1,if_pos pass.2.1,if_pos pass.2.2]
  cases e : ((S sk m (salt i) (word i)).r0 h p).2 with
  | none => rw [e] at ok; cases ok
  | some u => cases u; rfl

theorem Indexed.chooseAt (rows : Indexed sk m mark h retained word salt active)
    (i : ℕ) (on : active i) (hit : pick mark (word i) = some p) :
    ∃ τ : Place → Salt × BitVec 256, τ p = (salt i,word i) ∧
      ∀ v, retained v = true → Witness sk m mark h v (τ v) := by
  let τ := fun v => if v = p then (salt i,word i) else
    if live : retained v = true then Classical.choose (rows.witness v live) else (salt i,word i)
  refine ⟨τ,if_pos rfl,?_⟩
  intro v live
  by_cases e : v = p
  · subst v
    rw [show τ p = (salt i,word i) from if_pos rfl]
    exact rows.tested i on hit live
  · dsimp only [τ]
    rw [if_neg e,dif_pos live]
    exact Classical.choose_spec (rows.witness v live)

#print axioms Witness

#print axioms Indexed.tested
#print axioms Indexed.chooseAt
end Alias29.U2752.SignerLog.Reader.Replay
end
