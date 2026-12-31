import VerificationFixedHash

/-! One shared verifier budget, as requested in the discussion of #61.
The next stage receives exactly what remains after paying the current
stage. Any number of stages can use the budget, in machine order. The
entire charge for a HASH belongs to a single step. -/

namespace Alias29.U2752
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv

namespace VerifyStages

/-- Both bounds must cover the current stage *before* subtraction.
A terminal branch pays its prefix but needs no continuation. -/
inductive Across (image : Image) (h : Hash) : MachineState → Nat → Nat → Prop where
  | done {s b o used cost}
      (run : FixedSegment image h (fun _ => False) s used cost)
      (blocks : used ≤ b) (ordinary : cost ≤ o) : Across image h s b o
  | step {post : Boundary} {s b o used cost}
      (run : FixedSegment image h post s used cost)
      (blocks : used ≤ b) (ordinary : cost ≤ o)
      (tail : ∀ t, post t → Across image h t (b - used) (o - cost)) : Across image h s b o

variable {image : Image} {h : Hash} {s : MachineState} {b o : Nat}

namespace Across

/-- The two initial allowances suffice even if a later stage uses the
entire remainder. No relation to the old division into stages is required. -/
theorem close (run : Across image h s b o) :
    FixedSegment image h (fun _ => False) s b o := by
  induction run with
  | done last hb ho => exact last.weaken hb ho
  | step head hb ho _ ih =>
    exact (head.bind ih).weaken (Nat.add_sub_of_le hb).le (Nat.add_sub_of_le ho).le

/-- Staging neither adds slack nor restricts the order of calls.
Use `(paths h input).close` with `fixed_candidate_limits`. -/
theorem iff_fixed : Across image h s b o ↔ FixedSegment image h (fun _ => False) s b o :=
  ⟨close, fun run => .done run le_rfl le_rfl⟩

theorem weaken {B O : Nat} (run : Across image h s b o) (hb : b ≤ B) (ho : o ≤ O) :
    Across image h s B O := by
  induction run generalizing B O with
  | done last h1 h2 => exact .done last (h1.trans hb) (h2.trans ho)
  | step head h1 h2 _ ih =>
    exact .step head (h1.trans hb) (h2.trans ho)
      (fun t ht => ih t ht (Nat.sub_le_sub_right hb _) (Nat.sub_le_sub_right ho _))

/-- A HASH at a boundary can exceed the nominal allowance of the old
digest stage. Charge every block before continuing at the actual answer. -/
theorem hash (hf : fetch image s = some (.base .ECALL))
    (h0 : s.getReg .x5 = 0) (hv : hashArgumentsValid s = true)
    (hb : (hashInput s).blocks ≤ b)
    (next : Across image h (writeHash s (h (hashInput s))) (b - (hashInput s).blocks) o) :
    Across image h s b o := by
  let u := writeHash s (h (hashInput s))
  have run : FixedSegment image h (Eq u) s (hashInput s).blocks 0 :=
    .hash hf h0 hv (.next rfl)
  exact .step run hb (Nat.zero_le _) (fun _ ht => ht ▸ next)

theorem steps {t : MachineState} {k cost : Nat} (run : Steps image s k cost t)
    (ho : cost ≤ o) (next : Across image h t b (o - cost)) : Across image h s b o := by
  have head : FixedSegment image h (Eq t) s 0 cost := .steps run (.next rfl)
  exact .step head (Nat.zero_le _) ho (fun _ hu => hu ▸ next)

end Across

/-- Reuse an existing bounded stage at its own proved cost. Unused
blocks in its nominal allowance are available to later stages. -/
theorem Stage.across {A B : Boundary} {cap : Nat} (x : Stage image A B cap) (hs : A s)
    (hb : x.blocks ≤ b) (ho : x.ordinary ≤ o)
    (tail : ∀ t, B t → Across image h t (b - x.blocks) (o - x.ordinary)) : Across image h s b o :=
  .step ((x.run s hs).fixed h) hb ho tail

end VerifyStages
open VerifyStages

variable {image : Image} {s : MachineState} {p : VerifyPlan} {o : Nat}

/-- Preserve each individual boundary when importing an existing list
of segments. The list may be in any order and may start above one. -/
theorem Phases.across {bs : List Nat} (run : Phases image bs s o) (h : Hash) :
    Across image h s bs.sum o := by
  induction bs generalizing s o with
  | nil => exact .done (Segment.fixed run h) le_rfl le_rfl
  | cons n ns ih =>
    obtain ⟨post, cost, rest, budget, head, tail⟩ := run
    rw [List.sum_cons]
    exact .step (head.fixed h) (by omega) (by omega) fun t ht =>
      (ih (tail t ht)).weaken (by omega) (by omega)

/-- A permutation or redistribution of the plan's blocks is admissible
provided the sum of the new list still fits. -/
theorem Phases.within_plan {bs : List Nat} (run : Phases image bs s o)
    (col row : Nat) (bound : bs.sum ≤ (1 :: Cycles.ring :: p.stages col row).sum)
    (h : Hash) : Across image h s p.blocks o := by
  refine (run.across h).weaken ?_ le_rfl
  simp only [List.sum_cons] at bound
  have total := p.total col row
  omega

/-- In an old-style path the digest determines the later coordinates.
Each choice spends at most the remaining blocks and ordinary cycles. -/
theorem CheckedPath.across (run : CheckedPath image p s o) (h : Hash) :
    Across image h s p.blocks o := by
  obtain ⟨post, cost, rest, budget, first, next⟩ := run
  refine .step (first.fixed h) (by unfold VerifyPlan.blocks; omega) (by omega) ?_
  intro t ht
  obtain ⟨col, row, phases⟩ := next t ht
  have total := p.total col row
  exact (phases.across h).weaken (by rw [List.sum_cons]; omega) (by omega)

namespace AcrossExample

/-! Interpreter check for the first HASH crossing the old one-block
boundary. From a prepared state, execute HASH, ADDI a1, zero, 64, HASH,
then exit by fetch miss. Both source and destination are address zero. -/

def program : Image := ⟨[0x73, 0x04000593, 0x73], []⟩

def start (n : Nat) : MachineState :=
  initialMachine.setReg .x11 (BitVec.ofNat 64 (64 * n))

def afterFirst (n : Nat) (h : Hash) : MachineState :=
  writeHash (start n) (h (hashInput (start n)))

def second (n : Nat) (h : Hash) : MachineState :=
  ((afterFirst n h).setReg .x11 64).setPC 0x1008

/-- Even a fault after the two queries cannot erase the last block.
The forward direction reads the charge after three interpreter steps. -/
theorem exact_charge (n : Nat) (hv : hashArgumentsValid (start n) = true)
    (hb : (hashInput (start n)).blocks = n) (h : Hash) (cap : Nat) :
    Across program h (start n) cap 1 ↔ n + 1 ≤ cap := by
  have f1 : fetch program (start n) = some (.base .ECALL) := by
    rw [fetch, show (start n).pc = 0x1000 by rfl]
    rfl
  have f2 : fetch program (afterFirst n h) = some (.base (.ADDI .x11 .x0 64)) := by
    rw [fetch, show (afterFirst n h).pc = 0x1004 by rfl]
    rfl
  have op : ordinaryStep (afterFirst n h) (.base (.ADDI .x11 .x0 64)) = some (second n h) := rfl
  have f3 : fetch program (second n h) = some (.base .ECALL) := by
    rw [fetch, show (second n h).pc = 0x1008 by rfl]
    rfl
  have bytes : (second n h).getReg .x11 = 64 := rfl
  have hb₂ : (hashInput (second n h)).blocks = 1 := by
    simp only [hashInput, Query.blocks, bytes]
    decide +kernel
  have hv₂ : hashArgumentsValid (second n h) = true := by
    unfold hashArgumentsValid
    rw [show (second n h).getReg .x10 = 0 by rfl,
      bytes,
      show (second n h).getReg .x12 = 0 by rfl]
    decide +kernel
  have f4 : ∀ a, fetch program (writeHash (second n h) a) = none := by
    intro a
    rw [fetch, show (writeHash (second n h) a).pc = 0x100c by rfl]
    rfl
  constructor
  · intro run
    have bound := (run.close.sound 3).1
    rw [execute_hash 2 f1 rfl hv, evalWithAnswerFn_bind, evalWithAnswerFn_map] at bound
    change (hashInput (start n)).blocks +
      (evalWithAnswerFn h (execute program 2 (afterFirst n h))).compressions ≤ cap at bound
    rw [execute_ordinary 1 f2 op, evalWithAnswerFn_map] at bound
    simp only [Execution.charge, Nat.zero_add] at bound
    rw [execute_hash 0 f3 rfl hv₂, evalWithAnswerFn_bind, evalWithAnswerFn_map, hb] at bound
    simpa only [Execution.charge, execute, evalWithAnswerFn_pure, hb₂, Nat.add_zero] using bound
  · intro within
    refine Across.hash f1 rfl hv (by omega) ?_
    have one : Steps program (afterFirst n h) 1 1 (second n h) := .step f2 op (.refl _)
    refine Across.steps one le_rfl ?_
    refine Across.hash f3 rfl hv₂ ?_ ?_
    · rw [hb₂]
      omega
    · exact .done (.closed (.miss (f4 _))) (Nat.zero_le _) (Nat.zero_le _)

/-- 2,256 + 1 fits precisely. 2,257 + 1 would overdraw the same budget.
The kernel checks both byte lengths and address ranges. -/
theorem at_limit (h : Hash) :
    Across program h (start 2256) 2257 1 ∧ ¬ Across program h (start 2257) 2257 1 := by
  rw [exact_charge 2256 (by decide +kernel) (by decide +kernel),
      exact_charge 2257 (by decide +kernel) (by decide +kernel)]
  decide

end AcrossExample

#print axioms Across.close
#print axioms Across.iff_fixed
#print axioms Across.weaken
#print axioms Across.hash
#print axioms Across.steps
#print axioms Stage.across
#print axioms Phases.across
#print axioms Phases.within_plan
#print axioms CheckedPath.across
#print axioms AcrossExample.exact_charge
#print axioms AcrossExample.at_limit
end Alias29.U2752

-- rss41002
