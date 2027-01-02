import SignLogA5TopWalk2752

/-! Derive the saved heap on the isolated side from the actual boot.
See SignLogA5TopEntry2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps)
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Place)
open LowerLeaf (seedWords)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

theorem Paid.savedPath (x : Paid) : SavedPath.Data x.tree x.v := by
  obtain ⟨frame,room,_,_⟩ := x.returned.boot
  have limit := room.trans (show 4416150000 ≤ CYCLE_LIMIT by decide +kernel)
  have start := LogCap.startup_eq_first frame.pc limit frame.state frame.counter frame.paid
  unfold Paid.v
  rw [start]
  apply frame.path.transfer
  intro q hq
  unfold SavedPath.region at hq
  exact LogCap.first_mem _ q (by omega)

theorem Paid.topData (x : Paid) (p : Place) (y : ℕ) :
    SavedPath.Data x.tree (start x.v p y .ht2) := by
  let a := BitVec.ofNat 256 p.1.val
  apply x.savedPath.transfer
  intro q hq
  unfold SavedPath.region at hq
  change (decode (pay x.v 0 a p)).getMem q = _
  refine (Stores.attached_frame' (t := pay x.v 0 a p) rfl rfl
    (paid_decode x.v 0 a p).1 q ?_).trans ?_
  · refine ⟨by unfold Alias29.Images.Fields.Outside; omega,?_⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro (e|e|e|e|e|e|e|e|e) <;> rw [e] at hq <;> exact absurd hq (by decide)
  · simp only [pay,MachineState.getMem_setPC,MachineState.getMem_setReg,MachineState.writeWords]
    iterate 6 rw [MachineState.getMem_setMem_ne (by rintro rfl; exact absurd hq (by decide))]

variable {x : Paid} {s d w u : MachineState} {y : ℕ} {p : Place}

theorem Entry.topCall (entry : Entry x d w .ht2 y u s) (h : Hash)
    (which : p = baseAt x.p .ht2 ∨ p = chosenAt x.p .ht2) :
    let m := start x.v p y .ht2
    ∃ t n c, SameCall h .ht2 s m t n ∧ n ≤ 5523 ∧ c ≤ 5634 ∧
      Steps image m n c t ∧ HT3.Output p.2.2.2.val m t ∧ HT3.PathFrame m t := by
  intro m
  have data := x.topData p y
  have coords := Stores.A5.synthetic x.v p
  obtain ⟨t,n,c,steps,pre,trace,ln,lc,out,fr⟩ := topWalk h (s := m)
    (paid_decode x.v 0 (BitVec.ofNat 256 p.1.val) p).2 rfl p.2.2.2.isLt
    coords.row coords.cursor data.children data.table.top
  refine ⟨t,n,c,⟨pre,trace,out.pc,out.link,out.base,(entry.treeWord which).trans out.index.symm,
    ?_,out.pad⟩,ln,lc,steps,out,fr⟩
  have seed : seedWords s = seedWords m := entry.seed p
  rw [seed,seedWords,seedWords,out.frame 24 (by unfold HT3.Protected; decide),
    out.frame 16 (by unfold HT3.Protected; decide)]

#print axioms Paid.savedPath
#print axioms Paid.topData
#print axioms Entry.topCall
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
