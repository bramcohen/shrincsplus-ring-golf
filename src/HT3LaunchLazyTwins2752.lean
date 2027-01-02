import TopTwins

/-! Exact cost of a lazy twin scan. Low and high mismatches have
different prices. A complete match stops immediately and flags both records. -/
namespace Alias29.U2752.TopTwins
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

variable {s t u : MachineState}
  {im : Image} {base : Word} {n : Nat}

def missCost (s : MachineState) (i : Nat) :=
  if s.getMem (slot s i) ≠ s.getReg .x13 then 5 else 7

def scanCost (s : MachineState) : Nat → Nat → Nat
  | _,0 => 1
  | i,n+1 =>
    if s.getMem (slot s i) = s.getReg .x13 ∧ s.getMem (slot s i + 8) = s.getReg .x15 then 9
    else missCost s i + scanCost s (i+1) n

theorem Next.cost (a : Next s t) (i n : Nat) : scanCost s (i+1) n = scanCost t i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [scanCost,scanCost,ih (i+1),missCost,missCost,a.slot_succ,a.mem,a.mem,
      a.regs .x13 (by decide),a.regs .x15 (by decide)]

theorem scanCost_bound (s : MachineState) (i n : Nat) : scanCost s i n ≤ 7*n+2 := by
  induction n generalizing i with
  | zero => rw [scanCost]; decide
  | succ n ih =>
    have lim := ih (i+1)
    rw [scanCost,missCost]
    split_ifs <;> omega

private theorem miss_step (h : Ready s (n+1)) (block : CodeAt im base code) (pc : s.pc = base)
    (miss : ¬ Twin s (s.getReg .x16)) :
    ∃ t, Steps im s (missCost s 0) (missCost s 0) t ∧ t.pc = base ∧ Next s t := by
  have testRun := testSteps block pc
  rw [if_neg h.ne] at testRun
  let a := test.res.st.toState s (base+4)
  have ar : Read s a := ⟨SymState.regsPreserved rfl s _,fun _ => rfl⟩
  have lo := (ar.ready h).lowSteps block rfl
  rw [ar.mem,ar.regs .x16 (by decide),ar.regs .x13 (by decide)] at lo
  have probe : ∃ u, Steps im s (missCost s 0 - 2) (missCost s 0 - 2) u ∧
      Read s u ∧ u.pc = base+36 := by
    rw [missCost,slot_zero]
    by_cases l : s.getMem (s.getReg .x16) ≠ s.getReg .x13
    · rw [if_pos l] at lo ⊢
      exact ⟨_,testRun.trans lo,ar.trans ⟨SymState.regsPreserved rfl a _,fun _ => rfl⟩,rfl⟩
    rw [if_neg l] at lo ⊢
    let b := low.res.st.toState a (base+12)
    have br : Read s b := ar.trans ⟨SymState.regsPreserved rfl a _,fun _ => rfl⟩
    have hi := (br.ready h).highSteps block rfl
    have ne : s.getMem (s.getReg .x16+8) ≠ s.getReg .x15 :=
      fun same => miss ⟨not_ne_iff.mp l,same⟩
    rw [br.mem,br.regs .x16 (by decide),br.regs .x15 (by decide),if_pos ne] at hi
    exact ⟨_,(testRun.trans lo).trans hi,br.trans ⟨SymState.regsPreserved rfl b _,fun _ => rfl⟩,rfl⟩
  obtain ⟨u,run,r,p⟩ := probe
  have rest := olderSteps block p
  have regs : RegsPreserved [.x16,.x19] u (older.res.st.toState u base) :=
    SymState.regsPreserved rfl u _
  have cost : missCost s 0 - 2 + 2 = missCost s 0 := by unfold missCost; split <;> rfl
  refine ⟨_,(run.trans rest).of_eq cost cost,rfl,r.regs.trans regs (by simp) (by simp),r.mem,?_⟩
  rw [← r.regs .x16 (by decide)]
  rfl

theorem Ready.exact_scan (h : Ready s n) (block : CodeAt im base code) (pc : s.pc = base) :
    ∃ t, Steps im s (scanCost s 0 n) (scanCost s 0 n) t ∧ t.pc = base+44 ∧
      RegsPreserved [.x16,.x19,.x26] s t ∧ Outcome s t n := by
  induction n generalizing s with
  | zero =>
    have eq : s.getReg .x16 = s.getReg .x8 :=
      BitVec.eq_of_toNat_eq (by simpa using h.entries)
    have run := testSteps block pc
    rw [if_pos eq] at run
    exact ⟨_,run,rfl,SymState.regsPreserved rfl s _,.inl ⟨fun i hi => by omega,rfl,fun _ => rfl⟩⟩
  | succ n ih =>
    rw [scanCost]
    by_cases hit : Twin s (s.getReg .x16)
    · obtain ⟨u,k,path,out⟩ := h.step block pc
      obtain ⟨rfl,_,p,regs,mark⟩ := out.resolve_left (fun m => m.2.1 hit)
      rw [if_pos (by rw [slot_zero]; exact hit)]
      refine ⟨u,path,p,regs,.inr ⟨0,by omega,fun i hi => by omega,?_⟩⟩
      rw [slot_zero]
      exact ⟨hit,mark⟩
    obtain ⟨u,run,p,a⟩ := miss_step h block pc hit
    obtain ⟨v,tailRun,endPc,kept,out⟩ := ih (a.ready h) p
    rw [if_neg (by rw [slot_zero]; exact hit),a.cost]
    exact ⟨v,run.trans tailRun,endPc,a.regs.trans kept (by simp) (by simp),a.outcome hit out⟩

/-- Three ordinary instructions save END and dispatch to resume
in lazy mode, following the comparisons charged above. -/
theorem Layout.lazy_run (h : Layout s n) (block : CodeAt im base code) (pc : s.pc = base)
    (mode : s.getReg .x7 = 0) :
    ∃ t, Steps im s (scanCost s 0 n+3) (scanCost s 0 n+3) t ∧ Exit s t n base := by
  obtain ⟨u,run,p,kept,out⟩ := h.toReady.exact_scan block pc
  have fu : Frame u := by
    constructor <;> rw [kept .x4 (by decide)]
    exacts [h.frame.aligned,h.frame.room]
  obtain ⟨t,tail,saved⟩ := fu.finish block p
  rw [kept .x7 (by decide),mode,charge,if_pos rfl] at tail
  have word : t.getMem (s.getReg .x4) = endWord s := by
    rw [saved.mem,kept .x4 (by decide),if_pos rfl,endWord,endWord,
      kept .x4 (by decide),kept .x8 (by decide),h.unchanged out]
  refine ⟨_,run.trans tail,?_,kept.trans saved.regs (by simp) (by simp),?_,?_,?_,
    u,out,saved.regs _ (by decide),?_⟩
  · rw [saved.pc,kept .x7 (by decide)]
  · rw [saved.cursor,kept .x7 (by decide),kept .x8 (by decide)]
  · rw [word,endWord]
    exact (WordMem.extractWord32_replaceWord32_other _ _).2
  · have lim : MEMORY_BYTES < 2^32 := by decide
    have room := h.room
    have d : (32 : Word).toNat = 32 := rfl
    rw [word,endWord,(WordMem.extractWord32_replaceWord32_same _ _).2,
      BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    rfl
  · intro q ne
    rw [saved.mem,kept .x4 (by decide),if_neg ne]

#print axioms Next.cost
#print axioms scanCost_bound
#print axioms Ready.exact_scan
#print axioms Layout.lazy_run
end Alias29.U2752.TopTwins
