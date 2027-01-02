import ReaderPassingPath2752

/-! Final-list composition and the three root calls. See ReaderPassingExit2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Reader.Program (queryList queryList_bind queryList_pure)
open Alias29.Contest (machinePrograms)
open Alias29.U2752 (images2752 images2752_verify_finished)
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 16000

variable {h : Hash} {im : Image} {s t : MachineState} {xs ys : List Query}

def FinishCalls (h : Hash) (im : Image) (s : MachineState) (xs : List Query) : Prop :=
  ∃ j : Nat, ∀ fuel, queryList h (Riscv.execute im (fuel+j) s) = xs

theorem sim_calls {β : Type} {R : Execution → β → Nat → Nat → Prop}
    {exec : OracleComp HashSpec Execution} {ideal : OracleComp HashSpec β}
    (sim : ExecSim R exec ideal) (h : Hash) :
    queryList h exec = queryList h ideal := by
  induction sim with
  | pure _ => rfl
  | @query_bind R q f g _ ih =>
    change q :: queryList h (f (h q)) = q :: queryList h (g (h q))
    rw [ih (h q)]

theorem PrefixCalls.finish (a : PrefixCalls h im s t xs) (b : FinishCalls h im t ys) :
    FinishCalls h im s (xs ++ ys) := by
  obtain ⟨i,hi⟩ := a
  obtain ⟨j,hj⟩ := b
  refine ⟨i+j,fun n => ?_⟩
  rw [show n+(i+j) = n+j+i by omega, hi, hj]

theorem FinishCalls.verify {input : ShrincsGolf.Input images2752.sizes .verify}
    (a : FinishCalls h (images2752.image .verify) (initialState images2752 .verify input) xs) :
    queryList h (machinePrograms images2752 .verify input) = xs := by
  obtain ⟨i,hi⟩ := a
  unfold machinePrograms
  rw [map_calls]
  simp only [Submission.run,queryList_bind,queryList_pure,List.append_nil]
  rw [← calls_stable h _ _ i (images2752_verify_finished h input)]
  exact hi CYCLE_LIMIT

#print axioms sim_calls
#print axioms PrefixCalls.finish
#print axioms FinishCalls.verify
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
namespace Alias29.U2752.Verifier.PathFull
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open Alias29.Images.Startup (Node)
open Keygen.RootPackets (Pair)
open Uniform2752.Digest (Token)
open PathBudget (leafIndex treeKind shallow repeats start treeOrdinary treeBlocks)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

variable {k l : Fin 4} {i : Fin 3} {sig : Wire.Sig2752 k}
  {lf tree : Word} {x y : Node} {m : Token} {pk : PublicKey}
variable {s t : MachineState} {h : Hash}
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.VerifierRelease
open Uniform2752.Reader.Program (queryList)

def climbCalls (h : Hash) (sig : Wire.Sig2752 k) (l : Fin 4)
    (lf tree : Word) (x y : Node) :=
  TreeHead.query k l lf tree x y ::
    PathFold.foldCalls h sig (treeKind l) tree (repeats k l.succ) (start k l.succ)
      (leafIndex l lf >>> (1 : ℕ)) (BitVec.ofNat 64 (shallow k l + 1))
      (TreeHead.result h k l lf tree x y)

theorem climb_calls (r : PathBudget.Tree s sig l) (a : TreeHead.Inputs s lf tree x y)
    {z : Node} (ok : (climb h sig l lf tree x y).value = some z) :
    ∃ t, Reached s t sig l z (direction k l lf) ∧
      PrefixCalls h image s t (climbCalls h sig l lf tree x y) := by
  obtain ⟨u,d,first⟩ := TreeHead.head_calls r a h
  obtain ⟨t,done,path⟩ := PathFold.layer_calls h d.toAtReader
    ⟨d.kind,d.position,d.index,d.height,d.node⟩ ok
  exact ⟨t,⟨⟨u,d.toAtReader,done.complete,d.pc,d.layer,
    done.output.node,done.output.dir⟩,done.mem⟩,first.trans path⟩

private theorem calls_next {u v : MachineState} {z : Node} {dir : Word}
    (n : PathLast.Next u t v sig i z dir)
    (frame : ∀ q : Word, q.toNat < 4096 ∨ 4192 ≤ q.toNat → t.getMem q = s.getMem q) :
    Next s v sig i (PathLast.children sig i z dir) := by
  refine ⟨n.toPairAt, ⟨u, n.draw⟩, n.pc, ?_, fun q hq => (n.mem q).trans (frame q hq)⟩
  unfold PathLast.children Last.ordered
  have small : (BitVec.ofNat 128 (PathLast.sibling sig i z)).toNat < 131 * 2^120 := by
    rw [BitVec.toNat_ofNat]
    exact lt_of_le_of_lt (Nat.mod_le _ _) n.bound.2
  split
  · exact ⟨n.bound.1, small⟩
  · exact ⟨small, n.bound.1⟩

theorem lower_calls (r : PathBudget.Tree s sig i.castSucc)
    (a : TreeHead.Inputs s lf tree x y) {p : Pair}
    (ok : (lower h sig i lf tree x y).value = some p) :
    ∃ t, Next s t sig i p ∧ PrefixCalls h image s t (climbCalls h sig i.castSucc lf tree x y) := by
  unfold lower at ok
  obtain ⟨z,hz,last⟩ := (Report.finish_iff _ _ _).mp ok
  obtain ⟨t,⟨⟨u,reader,c⟩,frame⟩,run⟩ := climb_calls r a hz
  unfold handoff at last
  split at last
  · rename_i good
    obtain ⟨v,tail,n⟩ := c.next_draw reader.control good
    obtain rfl := Option.some.inj last
    refine ⟨v,calls_next n frame,?_⟩
    simpa only [List.append_nil] using run.trans (steps_calls h tail)
  · cases last

def topCalls (h : Hash) (sig : Wire.Sig2752 k) (lf tree : Word) (x y : Node)
    (m : Token) (pk : PublicKey) :=
  climbCalls h sig 3 lf tree x y ++
    match (climb h sig 3 lf tree x y).value with
    | none => []
    | some z => queryList h (Alias29.Images.Pk.root (Last.pair sig.top m z pk (direction k 3 lf)))

theorem top_calls (r : PathBudget.Tree s sig 3) (a : TreeHead.Inputs s lf tree x y)
    (field : Last.wide (s.getMem 12608) (s.getMem 12616) = sig.top.val)
    (mark : (s.getMem 4384).toNat = m.val) (key : KeyExit.Stored s pk)
    (ok : (top h sig lf tree x y m pk).value = some pk) :
    FinishCalls h image s (topCalls h sig lf tree x y m pk) := by
  obtain ⟨z,hz,bound,_⟩ := (accepts_iff _ _ _ _ _ _ _ _).mp ok
  obtain ⟨t,c,run⟩ := climb_calls r a hz
  obtain ⟨u,reader,done⟩ := c.via
  obtain ⟨v,st,index,entry⟩ := done.top_entry (m := m)
    (by rw [reader.mem 12608 (by decide),reader.mem 12616 (by decide),field])
    (by rw [reader.mem 4384 (by decide),mark])
    (key.keep (reader.mem 32 (by decide)) (reader.mem 40 (by decide)))
  have endRun : FinishCalls h image v
      (queryList h (Alias29.Images.Pk.root (Last.pair sig.top m z pk (direction k 3 lf)))) := by
    refine ⟨79 + Last.count (direction k 3 lf),fun fuel => ?_⟩
    have eq := sim_calls (entry.sim bound fuel) h
    rw [index,Nat.add_assoc] at eq
    exact eq
  rw [topCalls,hz]
  exact run.finish ((steps_calls h st).finish endRun)

#print axioms climb_calls
#print axioms lower_calls
#print axioms top_calls
end Alias29.U2752.Verifier.PathFull
