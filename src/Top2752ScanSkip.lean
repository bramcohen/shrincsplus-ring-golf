import Top2752ScanUseStep

/-! Skip the read-only part of a join's output grid. Stop just before
the next label hit, or arrive at the filter if there is none. -/
namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.TopBatch.Next (clob)
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

/-- From an active row i, allow eight steps per remaining comparison
and six per row end. Old-pair lookup and insertion are separate. -/
def gridSteps (m n i j : Nat) : Nat :=
  8 * ((m - 1 - i) * n + (n - j)) + 6 * (m - i)

private theorem grid_col {m n i j : Nat} (hj : j < n) :
    gridSteps m n i j = 8 + gridSteps m n i (j + 1) := by
  unfold gridSteps
  omega

private theorem grid_row {m n i : Nat} (hi : i + 1 < m) :
    gridSteps m n i n = 6 + gridSteps m n (i + 1) 0 := by
  have eq : m - 1 - i = m - 1 - (i + 1) + 1 := by omega
  unfold gridSteps
  simp only [eq, Nat.add_mul, Nat.one_mul]
  omega

theorem gridSteps_start {m : Nat} (hm : 0 < m) (n : Nat) :
    gridSteps m n 0 0 = (8 * n + 6) * m := by
  have eq : (m - 1) * n + n = n * m := by
    rw [← Nat.succ_mul, show (m - 1).succ = m by omega, Nat.mul_comm]
  simp only [gridSteps, Nat.sub_zero, eq, Nat.add_mul, Nat.mul_assoc]

theorem gridSteps_bound {m n L R : Nat} (hm : 0 < m) (left : m ≤ L) (right : n ≤ R) :
    gridSteps m n 0 0 ≤ (8 * R + 6) * L := by
  rw [gridSteps_start hm]
  exact Nat.mul_le_mul (by omega) left

variable {im : Image} {b : Word} {T : Leaves} {P : Nat} {F le re : List Ent}
  {lx ly : Nat → Ent → Nat × Nat} {cx cy : Nat} {Lu Ru : List Nat}
  {s t : MachineState} {es : List Ent} {out : List Nat} {i j : Nat}

/-- Zero or more misses and row ends. At a hit the allowance still
includes the comparison itself. At the filter the last row end has
used five steps instead of six. -/
def GridWalk (im : Image) (b : Word) (P : Nat) (le re : List Ent) (Lu Ru : List Nat)
    (s : MachineState) (i j : Nat) : Prop :=
  ∃ t k, Steps im s k k t ∧ RegsPreserved clob s t ∧ t.mem = s.mem ∧
    ((t.pc = TopCombine.loc b 351 ∧ pairsFrom P le re Lu Ru i j = [] ∧
      k + 1 = gridSteps Lu.length Ru.length i j) ∨
    ∃ (a d : Nat) (ha : a < Lu.length) (hd : d < Ru.length),
      t.pc = TopCombine.loc b 324 ∧
      t.getReg .x29 = TopBatch.w (outAt (2 * P) + 4 * a) ∧
      t.getReg .x31 = TopBatch.w (outAt (2 * P + 1) + 4 * d) ∧
      TopCombine.label t .x29 = TopCombine.label t .x31 ∧
      pairsFrom P le re Lu Ru i j = (Lu[a], Ru[d]) :: pairsFrom P le re Lu Ru a (d + 1) ∧
      k + 8 + gridSteps Lu.length Ru.length a (d + 1) = gridSteps Lu.length Ru.length i j)

private theorem GridWalk.pre {k a d : Nat}
    (tail : GridWalk im b P le re Lu Ru t a d)
    (run : Steps im s k k t) (regs : RegsPreserved clob s t) (mem : t.mem = s.mem)
    (ps : pairsFrom P le re Lu Ru i j = pairsFrom P le re Lu Ru a d)
    (pay : gridSteps Lu.length Ru.length i j = k + gridSteps Lu.length Ru.length a d) :
    GridWalk im b P le re Lu Ru s i j := by
  obtain ⟨u, n, steps, keep, same, exit⟩ := tail
  refine ⟨u, k + n, run.trans steps, regs.trans keep (fun _ x => x) (fun _ x => x),
    same.trans mem, ?_⟩
  rcases exit with ⟨pc, empty, cost⟩ | ⟨x,y,hx,hy,pc,left,right,hit,head,cost⟩
  · exact .inl ⟨pc, ps.trans empty, by omega⟩
  exact .inr ⟨x,y,hx,hy,pc,left,right,hit,ps.trans head,by omega⟩

/-- Follow the simulated row and column walk up to a hit or exhaustion.
Both exits preserve the memory and registers needed by CombAt.keep. -/
theorem CombAt.skip_grid (code : TopBatch.BatchImage im b) (hP : 2 ≤ P) (hP2 : P < 412)
    (h : CombAt T P F le re lx ly cx cy Lu Ru s es out) (pc : s.pc = TopCombine.loc b 324)
    (room : out.length < HT3.Frames.capacity P) (hi : i < Lu.length) (hj : j ≤ Ru.length)
    (x29 : s.getReg .x29 = TopBatch.w (outAt (2 * P) + 4 * i))
    (x31 : s.getReg .x31 = TopBatch.w (outAt (2 * P + 1) + 4 * j)) :
    GridWalk im b P le re Lu Ru s i j := by
  suffices step : ∀ g : TopBatch.Next.Layout, g.m = Lu.length → g.n = Ru.length →
      ∀ turns, TopBatch.Next.turns g i j ≤ turns → GridWalk im b P le re Lu Ru s i j from
    step (gP P F.length Lu.length Ru.length hP hP2 (by have := h.fcap; omega)
      h.kl.size h.kr.size) rfl rfl _ le_rfl
  intro g gm gn turns left
  induction turns generalizing s i j with
  | zero =>
    unfold TopBatch.Next.turns at left
    omega
  | succ turns ih =>
    have cur := h.cursor hP hP2 room hi hj x29 x31
    rcases hj.eq_or_lt with last | live
    · subst j
      obtain ⟨t,regs,mem,exit⟩ := TopBatch.Next.end_row code pc cur rfl
      rcases exit with ⟨fin,run,dest,-⟩ | ⟨more,run,dest,next⟩
      · change i + 1 = Lu.length at fin
        refine ⟨t,5,run,regs,mem,.inl ⟨dest,pairs_last le_rfl fin.symm.le,?_⟩⟩
        rw [gridSteps, show Lu.length - 1 - i = 0 by omega, Nat.zero_mul]
        omega
      change i + 1 < Lu.length at more
      have turn := TopBatch.Next.next_row (g := g) (i := i) gn.symm (by omega)
      have pay := grid_row (n := Ru.length) more
      have rest := ih (h.keep mem regs) dest more (Nat.zero_le _) next.left next.right (by omega)
      exact rest.pre run regs mem (pairs_row le_rfl more) pay
    have turn := TopBatch.Next.next_col (g := g) (i := i) (j := j) (by omega)
    have pay := grid_col (m := Lu.length) (i := i) live
    have cmp := label_iff hP hP2 h.kl h.kr i j hi live x29 x31
    by_cases hit : TopCombine.label s .x29 = TopCombine.label s .x31
    · have head := pairs_hit (j := P) (le := le) (re := re) (L := Lu) (i := i) live
        (by rw [List.getD_eq_getElem _ _ hi]; exact cmp.mp hit)
      rw [List.getD_eq_getElem _ _ hi] at head
      exact ⟨s,0,Steps.refl s,RegsPreserved.refl _ _,rfl,
        .inr ⟨i,j,hi,live,pc,x29,x31,hit,head,by omega⟩⟩
    have ps : pairsFrom P le re Lu Ru i j = pairsFrom P le re Lu Ru i (j + 1) := by
      apply pairs_miss live
      rw [List.getD_eq_getElem _ _ hi]
      exact Bool.eq_false_iff.mpr (fun eq => hit (cmp.mpr eq))
    obtain ⟨t,run,next,regs,mem,-,-,dest⟩ := TopBatch.Next.compare_one code pc cur live
    rw [if_pos (by simpa using hit)] at dest
    have rest := ih (h.keep mem regs) dest hi (Nat.succ_le_of_lt live) next.left next.right
      (by change TopBatch.Next.turns g i (j + 1) ≤ turns; omega)
    exact rest.pre run regs mem ps pay

#print axioms gridSteps_start
#print axioms gridSteps_bound
#print axioms CombAt.skip_grid
end Alias29.U2752.Top.Mem
