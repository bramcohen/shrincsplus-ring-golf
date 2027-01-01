import Top2752ScanSkip
import Top2752ScanUseOne

/-! Match the whole capped useB pass before filtering a recovery join.
The grid pays for read-only steps. Each output slot independently
pays for at most one old-pair lookup and one insertion. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (capacity)
open Alias29.U2752.TopBatch.Next (clob)
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000

/-- Allow one search of the complete prefix and an insertion into a
list of up to two capacities. A reused pointer needs only the search. -/
def hitSteps (c : Nat) : Nat := 7 * c + 16 + 14 * c + 58

structure GridDone (T : Leaves) (b : Word) (P : Nat) (F le re : List Ent)
    (lx ly : Nat → Ent → Nat × Nat) (cx cy : Nat) (Lu Ru : List Nat)
    (s : MachineState) (es : List Ent) (out : List Nat) (t : MachineState)
    (z : List Ent × List Nat) (cost : ExecCost) : Prop where
  comb : CombAt T P F le re lx ly cx cy Lu Ru t z.1 z.2
  pc : t.pc = TopCombine.loc b 351
  regs : RegsPreserved (tipRegs ++ clob) s t
  mem : ∀ p, Away P p → t.getMem p = s.getMem p
  fair : Fair cost
  growth : es.length + cost.blocks = z.1.length
  paid : out.length + cost.blocks ≤ z.2.length

variable {im : Image} {b : Word} {T : Leaves} {P : Nat} {F le re : List Ent}
  {lx ly : Nat → Ent → Nat × Nat} {cx cy : Nat} {Lu Ru : List Nat}
  {s t : MachineState} {es : List Ent} {out : List Nat} {i j : Nat}

theorem GridDone.blocks {z : List Ent × List Nat} {c : ExecCost}
    (g : GridDone T b P F le re lx ly cx cy Lu Ru s es out t z c) :
    out.length + c.blocks ≤ capacity P := g.paid.trans g.comb.size

/-- Every hit consumes one of the remaining slots. Skipping a run
of misses consumes only grid allowance, including the row changes. -/
theorem CombAt.use_grid (code : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412)
    (h : CombAt T P F le re lx ly cx cy Lu Ru s es out) (pc : s.pc = TopCombine.loc b 324)
    (room : out.length < capacity P) (bound : es.length ≤ F.length + out.length)
    (hi : i < Lu.length) (hj : j ≤ Ru.length)
    (x29 : s.getReg .x29 = TopBatch.w (outAt (2 * P) + 4 * i))
    (x31 : s.getReg .x31 = TopBatch.w (outAt (2 * P + 1) + 4 * j))
    (slots : Nat) (total : out.length + slots = capacity P) :
    SimRun im s (useB P le re F ((pairsFrom P le re Lu Ru i j).take slots) es out)
      (gridSteps Lu.length Ru.length i j + slots * hitSteps (capacity P))
      (GridDone T b P F le re lx ly cx cy Lu Ru s es out) := by
  induction slots generalizing s es out i j with
  | zero => omega
  | succ slots ih =>
    obtain ⟨u,k,skip,keep,same,exit⟩ := h.skip_grid code.batch hP hP2 pc room hi hj x29 x31
    have hu := h.keep same keep
    rcases exit with ⟨dest,empty,bill⟩ | ⟨a,d,ha,hd,dest,left,right,hit,head,bill⟩
    · rw [empty, List.take_nil, useB_nil]
      refine (SimRun.of_steps_val (es,out) skip).conseq (by omega) ?_
      rintro v z cost ⟨rfl,rfl,rfl⟩ -
      exact ⟨hu, dest, keep.mono (by decide), fun p _ => getMem_of_mem same p,
        fair_steps skip, rfl, le_rfl⟩
    rw [head, List.take_succ_cons, useB_cons_bind]
    have one := hu.one_hit code hP hP2 dest room bound ha hd left right hit
    have fee : 7 * F.length + 16 + (43 + (7 * es.length + 8) + 7) ≤ hitSteps (capacity P) := by
      have := h.fcap
      unfold hitSteps
      omega
    refine (SimRun.bind (SimRun.steps_then skip one)
      (m₂ := gridSteps Lu.length Ru.length a (d + 1) + slots * hitSteps (capacity P))
      (P₂ := fun v z _ => GridDone T b P F le re lx ly cx cy Lu Ru v z.1 z.2)
      ?_).conseq (by rw [Nat.succ_mul slots (hitSteps (capacity P))]; omega) ?_
    · rintro v z cost ⟨fee₁,⟨hv,size,grow,oneBlock,-,-,-,next⟩,-,rfl⟩ -
      rcases next with ⟨again,space,row,col⟩ | ⟨filter,full⟩
      · exact ih hv again (by omega) (by omega) ha (show d + 1 ≤ Ru.length by omega)
          row col (by omega)
      have done : slots = 0 := by omega
      rw [done, List.take_zero, useB_nil]
      refine (SimRun.of_steps_val z (Steps.refl v)).conseq (Nat.zero_le _) ?_
      rintro w z' cost' ⟨rfl,rfl,rfl⟩ -
      exact ⟨hv,filter,RegsPreserved.refl _ _,fun _ _ => rfl,fair_zero,rfl,le_rfl⟩
    rintro w z cost ⟨v,y,c₁,c₂,⟨fee₁,⟨-,size,grow,oneBlock,fair,regs,mem,-⟩,-,rfl⟩,-,tail,-,rfl⟩ -
    have kept : RegsPreserved (tipRegs ++ clob) s v :=
      keep.trans regs (by decide) (fun _ x => x)
    refine ⟨tail.comb, tail.pc, kept.trans tail.regs (fun _ x => x) (fun _ x => x),
      fun p hp => (tail.mem p hp).trans ((mem p hp).trans (getMem_of_mem same p)),
      Fair.add (Fair.add (fair_steps skip) fair) tail.fair, ?_, ?_⟩
    · have := tail.growth
      simp only [ExecCost.add]
      omega
    · have := tail.paid
      simp only [ExecCost.add]
      omega

/-- With no left output the prologue has already reached the filter. -/
theorem CombAt.use_empty (h : CombAt T P F le re lx ly cx cy Lu Ru s F [])
    (pc : s.pc = TopCombine.loc b 351) (empty : Lu = []) :
    SimRun im s (useB P le re F ((pairsB P le re Lu Ru).take (capAt P)) F [])
      0 (GridDone T b P F le re lx ly cx cy Lu Ru s F []) := by
  subst Lu
  rw [pairs_nil, List.take_nil, useB_nil]
  refine (SimRun.of_steps_val (F, ([] : List Nat)) (Steps.refl s)).conseq le_rfl ?_
  rintro w z cost ⟨rfl,rfl,rfl⟩ -
  exact ⟨h,pc,RegsPreserved.refl _ _,fun _ _ => rfl,fair_zero,rfl,le_rfl⟩

/-- The nonempty left output case after entering row zero. -/
theorem CombAt.use_start (code : HT3.Matched.Blocks im b) (hP : 2 ≤ P) (hP2 : P < 412)
    (h : CombAt T P F le re lx ly cx cy Lu Ru s F []) (pc : s.pc = TopCombine.loc b 324)
    (room : 0 < capacity P) (rows : 0 < Lu.length)
    (x29 : s.getReg .x29 = TopBatch.w (outAt (2 * P)))
    (x31 : s.getReg .x31 = TopBatch.w (outAt (2 * P + 1))) :
    SimRun im s (useB P le re F ((pairsB P le re Lu Ru).take (capAt P)) F [])
      ((8 * capacity (2 * P + 1) + 6) * capacity (2 * P) + capacity P * hitSteps (capacity P))
      (GridDone T b P F le re lx ly cx cy Lu Ru s F []) := by
  have cap : capAt P = capacity P := (capacity_eq hP).symm
  rw [cap, pairs_start rows]
  have run := h.use_grid code hP hP2 pc room le_rfl rows (Nat.zero_le _) x29 x31
    (capacity P) (Nat.zero_add _)
  exact run.conseq (Nat.add_le_add (gridSteps_bound rows h.kl.size h.kr.size) le_rfl)
    (fun _ _ _ ok _ => ok)

#print axioms GridDone.blocks
#print axioms CombAt.use_grid
#print axioms CombAt.use_empty
#print axioms CombAt.use_start
end Alias29.U2752.Top.Mem
