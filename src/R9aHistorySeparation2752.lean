import R9aSharedFailure2752
import SignGiveUpCover2752

/-! See R9aHistorySeparation2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.Reader.Replay
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64
open Alias29.Contest.SaltWire (Salt)
open Alias29.Images.FieldTree (Node)
open Uniform2752.Digest (Place Mark pick)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.PhysSelect (addrEq excluded)
open Uniform2752.Loop (History)
open Uniform2752.GiveUp.Phys (EstablishedPhys selectPhys_some)
open Scan.TargetStages (visit)

variable {sk : SecretKey} {m : Message} {h : Hash} {mark : Mark} {pair : Node × Node}
  {sa sb : Salt} {a b : BitVec 256} {p q r : Place} {f g : Stage}
  {D : Finset Query} {x : Uniform2752.RetryPrefix.Env D (2^25)}
  {n : Nat} {s : MachineState} {fs : History Place}

theorem establishedPick (rows : EstablishedPhys s mark (visit sk m) n fs x)
    (u : Place × Stage) (mem : u ∈ fs) :
    ∃ sa a, pick mark a = some u.1 ∧
      evalWithAnswerFn (Uniform2752.RetryPrefix.table s x) (visit sk m sa a u.1) = Sum.inl u.2 := by
  induction fs with
  | nil => cases mem
  | cons v vs ih =>
    obtain ⟨⟨j,_,_,hit,bad⟩,tail⟩ := rows
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_,_,(selectPhys_some hit).1,bad⟩
    · exact ih tail rest

private theorem establishedFresh (rows : EstablishedPhys s mark (visit sk m) n fs x) :
    fs.Pairwise fun a b => ¬ addrEq b.2 a.1 b.1 := by
  induction fs with
  | nil => exact .nil
  | cons u us ih =>
    obtain ⟨⟨j,_,_,hit,_⟩,tail⟩ := rows
    exact List.pairwise_cons.mpr ⟨fun v mem same =>
      (selectPhys_some hit).2 ⟨v,mem,same⟩,ih tail⟩

theorem establishedApart (rows : EstablishedPhys s mark (visit sk m) n fs x) :
    fs.Pairwise apart := by
  refine apartOfFailures (sk := sk) (m := m) (h := Uniform2752.RetryPrefix.table s x)
    ?_ (establishedFresh rows)
  intro e he
  obtain ⟨sa,a,_,bad⟩ := establishedPick rows e he
  exact ⟨sa,a,bad⟩

theorem excludedReplay
    (rows : EstablishedPhys s mark (visit sk m) n fs x)
    (root : evalWithAnswerFn (Uniform2752.RetryPrefix.table s x)
      (Top.root Top.scanFull sk) = some pair)
    (hit : pick mark a = some p) (skip : excluded fs p) (sa : Salt) :
    ∃ u ∈ fs, addrEq u.2 p u.1 ∧
      evalWithAnswerFn (Uniform2752.RetryPrefix.table s x) (visit sk m sa a p) = Sum.inl u.2 ∧
      ∀ v ∈ fs, addrEq v.2 p v.1 → u = v := by
  obtain ⟨u,mem,same⟩ := skip
  obtain ⟨sb,b,origin,bad⟩ := establishedPick rows u mem
  exact ⟨u,mem,same,sharedFailure root origin hit bad same sa,
    fun _ vm other => coverUnique (establishedApart rows) mem vm same other⟩

#print axioms establishedFresh
#print axioms establishedPick
#print axioms establishedApart
#print axioms excludedReplay
end Alias29.U2752.SignerLog.Reader.Replay
end
