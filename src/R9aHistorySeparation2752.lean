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

def apart (u v : Place × Stage) : Prop :=
  ∀ r, addrEq u.2 r u.1 → addrEq v.2 r v.1 → False

private theorem nested (rp : addrEq f r p) (rq : addrEq g r q)
    (fresh : ¬ addrEq g p q) : f ≠ Stage.owner ∧ addrEq f q p := by
  cases f <;> cases g <;> simp only [addrEq] at rp rq fresh ⊢
  all_goals first
    | exact (fresh (rp.symm.trans rq)).elim
    | exact (fresh ((congrArg Prod.snd rp).symm.trans rq)).elim
    | exact (fresh ((congrArg (fun t => t.2.2) rp).symm.trans rq)).elim
    | exact (fresh ((congrArg (fun t => t.2.2.2) rp).symm.trans rq)).elim
    | exact ⟨(by intro e; cases e),(congrArg Prod.snd rq).symm.trans rp⟩
    | exact ⟨(by intro e; cases e),(congrArg (fun t => t.2.2) rq).symm.trans rp⟩
    | exact ⟨(by intro e; cases e),(congrArg (fun t => t.2.2.2) rq).symm.trans rp⟩

theorem failuresApart
    (left : evalWithAnswerFn h (visit sk m sa a p) = Sum.inl f)
    (right : evalWithAnswerFn h (visit sk m sb b q) = Sum.inl g)
    (fresh : ¬ addrEq g p q) : apart (p,f) (q,g) := by
  intro r rp rq
  obtain ⟨upper,same⟩ := nested (p := p) (q := q) (r := r) (f := f) (g := g) rp rq fresh
  have eq : f = g := Sum.inl.inj ((upperSharedFailure left same upper sb b).symm.trans right)
  subst g
  apply fresh
  cases f <;> simp only [addrEq] at same ⊢ <;> exact same.symm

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

theorem establishedApart (rows : EstablishedPhys s mark (visit sk m) n fs x) :
    fs.Pairwise apart := by
  induction fs with
  | nil => exact .nil
  | cons u us ih =>
    obtain ⟨⟨j,_,_,hit,bad⟩,tail⟩ := rows
    refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
    intro v mem
    obtain ⟨sb,b,_,other⟩ := establishedPick tail v mem
    exact failuresApart (sk := sk) (m := m) (p := u.1) (f := u.2) (q := v.1) (g := v.2)
      bad other (fun same => (selectPhys_some hit).2 ⟨v,mem,same⟩)

theorem coverUnique (sep : fs.Pairwise apart)
    {u v : Place × Stage} (hu : u ∈ fs) (hv : v ∈ fs)
    (ru : addrEq u.2 r u.1) (rv : addrEq v.2 r v.1) : u = v := by
  induction fs with
  | nil => cases hu
  | cons w ws ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sep
    rcases List.mem_cons.mp hu with eq | um
    · subst u
      rcases List.mem_cons.mp hv with eq | vm
      · exact eq.symm
      · exact (head v vm r ru rv).elim
    · rcases List.mem_cons.mp hv with eq | vm
      · subst v
        exact (head u um r rv ru).elim
      · exact ih tail um vm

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

#print axioms apart

#print axioms nested
#print axioms failuresApart
#print axioms establishedPick
#print axioms establishedApart
#print axioms coverUnique
#print axioms excludedReplay
end Alias29.U2752.SignerLog.Reader.Replay
end
