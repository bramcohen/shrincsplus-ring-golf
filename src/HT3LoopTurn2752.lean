import HT3LoopOutside2752

/-! Recover each recorded ordinary turn. A reuse action fixes the scan
cost but only limits its append to six or seven instructions. No exit
instruction can reach another turn boundary in one step. -/
namespace Alias29.U2752.HT3.Loop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items)
open TopCombine (loc)
open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1500000

variable {im : Image} {b : Word} {s t u : MachineState} {g : Layout}
variable {p m n i j k : Nat} {xs ys : Items} {c : ExecCost}

open TopBatch.Next (Action Query)
open TopCombine (agrees cost slot ticks)

theorem same_query (a : Query g s t i j) (z : Query g s u i j) (n : Nat) :
    (agrees t (slot t n) ↔ agrees u (slot u n)) ∧ cost t n = cost u n := by
  have same (q : Word) : TopCombine.read t q = TopCombine.read u q := by
    rw [TopCombine.read,TopCombine.read,MachineState.getWord32,MachineState.getWord32,
      MachineState.getMem,MachineState.getMem,a.mem,z.mem]
  constructor
  · simp only [agrees,slot,a.start,z.start,a.left,z.left,a.right,z.right,same]
  · induction n with
    | zero => rfl
    | succ n ih => simp only [cost,ih,ticks,slot,a.start,z.start,a.left,z.left,same]

private theorem near {zs : Items} {l : Nat} (a : Action g s xs i j ys k)
    (z : Action g s xs i j zs l) : k ≤ l+1 ∧ l ≤ k+1 := by
  cases a with
  | last | reset => cases z <;> omega
  | skip live ne =>
    cases z with
    | issue _ q _ | reuse _ q _ _ _ => exact absurd q.equal ne
    | _ => omega
  | issue live q miss =>
    cases z with
    | issue _ r _ => rw [(same_query q r g.r).2]; omega
    | reuse _ r lt _ hit => exact ((miss _ lt).2 ((same_query q r _).1.mpr hit)).elim
    | skip _ ne => exact absurd q.equal ne
    | _ => omega
  | @reuse t k live q lt prev hit =>
    cases z with
    | issue _ r miss => exact ((miss _ lt).2 ((same_query q r _).1.mp hit)).elim
    | @reuse u l _ r _ old found =>
      have eq : k = l := by
        rcases Nat.lt_trichotomy k l with h|h|h
        · exact ((old _ h).2 ((same_query q r _).1.mp hit)).elim
        · exact h
        · exact ((prev _ h).2 ((same_query q r _).1.mpr found)).elim
      subst l
      rw [(same_query q r k).2]
      split <;> split <;> omega
    | skip _ ne => exact absurd q.equal ne
    | _ => omega

private def Boundary (b : Word) (s : MachineState) :=
  s.pc = loc b 324 ∨ s.pc = loc b 351 ∨ s.pc = loc b 240

private theorem no_adjacent {op : Instruction} (code : Matched.Blocks im b) (pc : Boundary b s)
    (f : fetch im s = some op) (st : ordinaryStep s op = some t) (next : Boundary b t) : False := by
  rcases pc with pc|pc|pc
  · have eq : fetch im s = some (.base (.LWU .x8 .x28 116)) :=
      (CodeAt.fetch_at code.batch.batch 24 0x074e6403 rfl s
        (by rw [pc,loc,loc,BitVec.add_assoc]; rfl)).trans rfl
    cases Option.some.inj (f.symm.trans eq)
    unfold ordinaryStep at st
    split at st <;> try contradiction
    rename_i heq
    cases heq
    split at st <;> cases st
    simp only [Boundary,execInstrBr,MachineState.setPC,pc,loc,BitVec.add_assoc,
      BitVec.add_right_inj] at next
    exact absurd next (by decide)
  · have eq : fetch im s = some (.base (.BEQ .x4 .x6 100)) :=
      (CodeAt.fetch_at code.batch.batch 51 0x06620263 rfl s
        (by rw [pc,loc,loc,BitVec.add_assoc]; rfl)).trans rfl
    cases Option.some.inj (f.symm.trans eq)
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true] at st
    split at st <;> cases st <;> simp only [Boundary,MachineState.setPC,pc,loc,BitVec.add_assoc,
      BitVec.add_right_inj] at next <;> exact absurd next (by decide)
  · have eq : fetch im s = some (.base (.BEQ .x4 .x6 512)) :=
      (CodeAt.fetch_at code.hash 34 _ rfl s
        (by rw [pc,loc,loc,BitVec.add_assoc]; rfl)).trans rfl
    cases Option.some.inj (f.symm.trans eq)
    simp only [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,if_true] at st
    split at st <;> cases st <;> simp only [Boundary,MachineState.setPC,pc,loc,BitVec.add_assoc,
      BitVec.add_right_inj] at next <;> exact absurd next (by decide)

private theorem short {l r d : Nat} (code : Matched.Blocks im b)
    (a : Steps im s k r t) (z : Steps im s l d u) (le : k ≤ l) (hi : l ≤ k+1)
    (pc : Boundary b t) (next : Boundary b u) : u = t := by
  induction a generalizing l d with
  | refl =>
    cases z with
    | refl => rfl
    | @step _ _ _ _ n _ f st tail =>
      have eq : n = 0 := by omega
      subst n
      cases tail
      exact (no_adjacent code pc f st next).elim
  | step f a _ ih =>
    cases z with
    | refl => omega
    | step g z tail =>
      cases Option.some.inj (f.symm.trans g)
      cases Option.some.inj (a.symm.trans z)
      exact ih tail (by omega) (by omega) pc

private theorem exit_pc (tr : History im b g p m n s xs t ys c) : Boundary b s := by
  cases tr with
  | finish pc => exact .inr (.inl pc)
  | turn pc => exact .inl pc
  | insert pc => exact .inr (.inr pc)

theorem turn_replay (code : Matched.Blocks im b)
    (pc : s.pc = loc b 324) (v : Live g p m n s xs i j) (run : Steps im s k k u)
    (a : Action g s xs i j ys k) {zs : Items} (rest : History im b g p m n u ys t zs c) :
    ∃ vs l, TopBatch.Next.Turn b g s u xs vs i j l := by
  obtain ⟨z,vs,l,st,_,turn⟩ := TopBatch.Next.step code.batch pc v.cur
  obtain ⟨lo,hi⟩ := near a turn.effect
  have next : Boundary b z := by
    cases turn.dest with
    | again here => exact .inl here
    | filter here => exact .inr (.inl here)
    | matched here => exact .inr (.inr here)
  have eq : u = z := by
    rcases le_total k l with le|le
    · exact (short code run st le hi (exit_pc rest) next).symm
    · exact short code st run le lo next (exit_pc rest)
  subst z
  exact ⟨vs,l,turn⟩

theorem turn_tree (code : Matched.Blocks im b) (h : Bounds g p m)
    (pc : s.pc = loc b 324) (v : Live g p m n s xs i j) (run : Steps im s k k u)
    (a : Action g s xs i j ys k) {zs : Items} (rest : History im b g p m n u ys t zs c) :
    u.getMem 0x2008 = s.getMem 0x2008 := by
  obtain ⟨_,_,turn⟩ := turn_replay code pc v run a rest
  have := h.parent.1
  have := h.parent.2.2
  have := g.frame.2.2
  have := g.children.2
  have := g.slots.2
  refine mem_of_halves (x := 0x2008) ⟨by decide,by decide⟩ ?_ ?_
  · exact turn.frame 0x2008 ⟨by decide,by decide⟩ (by omega) (by omega)
  · exact turn.frame 0x200c ⟨by decide,by decide⟩ (by omega) (by omega)

#print axioms same_query
#print axioms turn_replay
#print axioms turn_tree
end Alias29.U2752.HT3.Loop
