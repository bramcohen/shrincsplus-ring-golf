import TopBatchTips2752
import TopCombine2752

/-! From combine to the first equal child labels or exhaustion.
All range and label conditions refer to the incoming memory. -/

namespace Alias29.U2752.TopBatch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

variable {im : Image} {b : Word} {s t u : MachineState} {m n i j : Nat}

/-- Index 300 is full. Both code witnesses are checked on the same
image, with all branch addresses measured from the HT3 entry b. -/
structure BatchImage (im : Image) (b : Word) : Prop where
  batch : CodeAt im (loc b 300) TopBatch.code
  combine : TopCombine.Code im b

theorem keygen_batch : BatchImage Keygen.Image2752.image 0x1148 := ⟨keygen_at, keygen⟩
theorem signer_batch : BatchImage Signer.image 0x5808 := ⟨signer_at, signer⟩

theorem combinePC (b : Word) : combine (loc b 300) = loc b 318 := by
  unfold combine atPC loc
  rw [BitVec.add_assoc]; rfl

theorem filterPC (b : Word) : atPC (loc b 300) 51 = loc b 351 := by
  unfold atPC loc
  rw [BitVec.add_assoc]; rfl

/-- Pure view of the list registers before the search starts. -/
def prepared (s : MachineState) :=
  ((s.setReg .x28 (child s)).setReg .x29 (TopCombine.read s (child s + 48))).setReg
    .x30 (TopCombine.read s (child s + 52))

structure Children (s : MachineState) (m n : Nat) : Prop where
  frame : span (s.getReg .x4) 64
  lists : Lists (prepared s) m n

private structure SameLists (s t : MachineState) : Prop where
  mem : t.mem = s.mem
  kids : t.getReg .x28 = s.getReg .x28
  cursor : t.getReg .x29 = s.getReg .x29
  limit : t.getReg .x30 = s.getReg .x30

private theorem SameLists.word (e : SameLists s t) (p : Word) :
    TopCombine.read t p = TopCombine.read s p := by
  rw [TopCombine.read, MachineState.getWord32, MachineState.getMem, e.mem]; rfl

private theorem SameLists.lists (e : SameLists s t) (h : Lists s m n) : Lists t m n := by
  constructor
  · rw [e.kids]; exact h.kids
  · rw [e.cursor, e.limit]
    refine ⟨h.left.space, h.left.last, ?_⟩
    intro k hk
    rw [ptr, e.word]; exact h.left.records k hk
  · have fst : rightStart t = rightStart s := by rw [rightStart, e.kids, e.word]; rfl
    have last : rightEnd t = rightEnd s := by rw [rightEnd, e.kids, e.word]; rfl
    rw [fst, last]
    refine ⟨h.right.space, h.right.last, ?_⟩
    intro k hk
    rw [ptr, e.word]; exact h.right.records k hk

private theorem SameLists.match_iff (e : SameLists s t) :
    Match t i j ↔ Match s i j := by
  unfold Match ptr lp rp rightStart
  simp only [e.word, e.kids, e.cursor]

structure Pair (s t : MachineState) (m n i j : Nat) : Prop where
  first : First (prepared s) m n i j
  left : t.getReg .x17 = ptr (prepared s) (lp (prepared s) i)
  right : t.getReg .x18 = ptr (prepared s) (rp (prepared s) j)
  row : t.getReg .x29 = lp (prepared s) i
  col : t.getReg .x31 = rp (prepared s) (j+1)

theorem Pair.after {cl : List Reg} (pair : Pair s t m n i j) (r : RegsPreserved cl t u)
    (safe : ∀ q ∈ [.x17,.x18,.x29,.x31], q ∉ cl) : Pair s u m n i j :=
  ⟨pair.first, (r _ (safe _ (by decide))).trans pair.left,
    (r _ (safe _ (by decide))).trans pair.right, (r _ (safe _ (by decide))).trans pair.row,
    (r _ (safe _ (by decide))).trans pair.col⟩

theorem combine_search (c : BatchImage im b) (pc : u.pc = combine (loc b 300))
    (a : Kept s u) (h : Children s m n) :
    ∃ t k, Steps im u (4+k) (4+k) t ∧ k ≤ (8*n+6)*m+1 ∧ Kept s t ∧ t.getReg .x7 = 2 ∧
      ((NoRows (prepared s) m n ∧ k = (8*n+6)*m+1 ∧ t.pc = loc b 351) ∨
       ∃ i j, Pair s t m n i j ∧ k = pairCost n i j ∧ t.pc = loc b 332) := by
  have frame := a.regs .x4 (by decide)
  have kids : child u = child s := by rw [child, frame, a.read]; rfl
  obtain ⟨v, load, here, keep, mode, left, cur, last⟩ :=
    enter c.combine (pc.trans (combinePC _)) (by rw [frame]; exact h.frame)
      (by rw [kids]; exact h.lists.kids)
  rw [kids] at left
  rw [kids, a.read] at cur last
  have same : SameLists (prepared s) v := ⟨keep.mem.trans a.mem, left, cur, last⟩
  obtain ⟨t,k,run,bound,stable,result⟩ := search c.combine here (same.lists h.lists)
  refine ⟨t,k,load.trans run,bound,(a.trans keep).trans stable.toKept, stable.mode.trans mode, ?_⟩
  rcases result with ⟨no,cost,exit,_⟩ | ⟨i,j,hit,cost,exit,row,col,l,r⟩
  · exact .inl ⟨fun i hi j hj eq => no i hi j hj (same.match_iff.mpr eq),cost,exit⟩
  · have first : First (prepared s) m n i j :=
      ⟨hit.left,hit.right,fun i hi j hj eq => hit.rows i hi j hj (same.match_iff.mpr eq),
       fun j hj eq => hit.cols j hj (same.match_iff.mpr eq),same.match_iff.mp hit.hit⟩
    simp only [ptr,lp,rp,rightStart,same.cursor, same.kids, same.word] at l r row col
    exact .inr ⟨i,j,⟨first,l,r,row,col⟩,cost,exit⟩

/-- At the root there is no output buffer or old-pair lookup.
Either offer the first equal pair in mode two or branch to miss. -/
theorem combine_root (c : BatchImage im b) (pc : s.pc = combine (loc b 300))
    (root : s.getReg .x4 = s.getReg .x6) (h : Children s m n) :
    ∃ t k, Steps im s k k t ∧ k ≤ (8*n+6)*m+6 ∧ Kept s t ∧ t.getReg .x7 = 2 ∧
      ((NoRows (prepared s) m n ∧ k = (8*n+6)*m+6 ∧ t.pc = miss (loc b 300)) ∨
       ∃ i j, Pair s t m n i j ∧ k = 5+pairCost n i j ∧ t.pc = loc b 368) := by
  obtain ⟨u,k,run,bound,a,mode,result⟩ :=
    combine_search c pc ⟨.refl _ _,rfl⟩ h
  have eq : u.getReg .x4 = u.getReg .x6 := by
    rw [a.regs .x4 (by decide), a.regs .x6 (by decide), root]
  rcases result with ⟨none,cost,exit⟩ | ⟨i,j,hit,cost,exit⟩
  · have last := root_miss c.batch (exit.trans (filterPC _).symm) eq
    exact ⟨_,_,run.trans last,by omega,⟨a.regs,a.mem⟩,mode,.inl ⟨none,by omega,rfl⟩⟩
  · have last := offer c.combine exit eq
    exact ⟨_,_,run.trans last,by omega,⟨a.regs,a.mem⟩,mode,
      .inr ⟨i,j,⟨hit.first,hit.left,hit.right,hit.row,hit.col⟩,by omega,rfl⟩⟩

end Alias29.U2752.TopBatch
