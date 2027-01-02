import TopReturn2752
import TopBatchSearch2752

/-! The root scans in row-major order. Its first equal labels reach
offer in mode two, so even a nonzero old twin register cannot restart
the batch. The entire scan and return preserve the incoming memory. -/
namespace Alias29.U2752.HT3.Root
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopCombine (loc ptr lp rp NoRows First pairCost)
open TopBatch (prepared)
set_option maxRecDepth 7000
set_option maxHeartbeats 1150000

variable {s t u : MachineState} {im : Image} {b ra : Word} {m n i j : Nat}

structure Ready (s : MachineState) (b ra : Word) (m n : Nat) : Prop where
  pc : s.pc = loc b 318
  root : s.getReg .x4 = s.getReg .x6
  children : TopBatch.Children s m n
  saved : TopCall.Saved s ra

def left (s : MachineState) (i : Nat) := ptr (prepared s) (lp (prepared s) i)
def right (s : MachineState) (j : Nat) := ptr (prepared s) (rp (prepared s) j)

/-- A pure view of just the two record pointers, in the original heap. -/
def chosen (s : MachineState) (i j : Nat) :=
  (s.setReg .x17 (left s i)).setReg .x18 (right s j)

def Aligned (s : MachineState) (i j : Nat) :=
  (left s i).toNat % 8 = 0 ∧ (right s j).toNat % 8 = 0

def clobber := TopCombine.scratch ++ TopCall.changed
def successCost (n i j : Nat) := (5 + pairCost n i j) + 9
def missCost (m n : Nat) := ((8*n+6)*m+6) + 7

structure Returned (s t : MachineState) (ra status : Word) (p : Keygen.RootPackets.Pair) : Prop where
  pc : t.pc = ra &&& ~~~1#64
  link : t.getReg .x1 = ra
  flag : t.getReg .x10 = status
  limbs : Keygen.RootPackets.Nodes t p
  regs : RegsPreserved clobber s t
  mem : t.mem = s.mem

structure Accepted (s t : MachineState) (ra : Word) (m n i j : Nat) : Prop
    extends Returned s t ra 1 (TopCall.pair (chosen s i j)) where
  first : First (prepared s) m n i j
  x17 : t.getReg .x17 = left s i
  x18 : t.getReg .x18 = right s j
  row : t.getReg .x29 = lp (prepared s) i
  col : t.getReg .x31 = rp (prepared s) (j+1)

theorem Ready.saved_after (h : Ready s b ra m n) (keep : TopCombine.Kept s u) :
    TopCall.Saved u ra := by
  refine ⟨(keep.regs _ (by decide)).trans h.saved.ctrl,?_⟩
  rw [MachineState.getMem,keep.mem]
  exact h.saved.link

theorem unique {i' j' : Nat} (a : First s m n i j) (b : First s m n i' j') :
    i = i' ∧ j = j' := by
  have x : i = i' := by
    rcases lt_trichotomy i i' with lt|eq|gt
    · exact False.elim (b.rows i lt j a.right a.hit)
    · exact eq
    · exact False.elim (a.rows i' gt j' b.right b.hit)
  subst i'
  refine ⟨rfl,?_⟩
  rcases lt_trichotomy j j' with lt|eq|gt
  · exact False.elim (b.cols j lt a.hit)
  · exact eq
  · exact False.elim (a.cols j' gt b.hit)

theorem offer (code : TopBatch.BatchImage im b) (h : Ready s b ra m n)
    (first : First (prepared s) m n i j) (al : Aligned s i j) :
    ∃ u, Steps im s (5+pairCost n i j) (5+pairCost n i j) u ∧
      TopCombine.Kept s u ∧ TopBatch.Pair s u m n i j ∧ u.getReg .x7 = 2 ∧
      TopCall.Terminal b u (some (TopCall.pair (chosen s i j))) ∧ TopCall.Saved u ra := by
  obtain ⟨u,k,run,_,keep,mode,exit⟩ :=
    TopBatch.combine_root code (h.pc.trans (TopBatch.combinePC _).symm) h.root h.children
  rcases exit with ⟨none,_,_⟩ | ⟨x,y,pair,cost,pc⟩
  · exact False.elim (none i first.left j first.right first.hit)
  obtain ⟨rfl,rfl⟩ := unique first pair.first
  subst k
  have l : TopCombine.span (left s i) 32 := h.children.lists.left.records _ first.left
  have r : TopCombine.span (right s j) 32 := h.children.lists.right.records _ first.right
  refine ⟨u,run,keep,pair,mode,⟨pc,by rw [mode]; exact fun h => (by decide : (2 : Word) ≠ 0) h.1,?_,?_,?_⟩,h.saved_after keep⟩
  · rw [pair.left]
    exact TopCall.fits_of_bounds al.1 (by have := l.2; unfold left at this; omega)
  · rw [pair.right]
    exact TopCall.fits_of_bounds al.2 (by have := r.2; unfold right at this; omega)
  · unfold TopCall.pair TopCall.node
    simp only [pair.left,pair.right,MachineState.getMem,keep.mem]
    rfl

theorem accept (code : TopBatch.BatchImage im b) (ret : TopCall.Code im b)
    (h : Ready s b ra m n) (first : First (prepared s) m n i j) (al : Aligned s i j) :
    ∃ t, Steps im s (successCost n i j) (successCost n i j) t ∧ Accepted s t ra m n i j := by
  obtain ⟨u,scan,keep,pair,mode,⟨pc,done,l,r,eq⟩,saved⟩ := offer code h first al
  obtain ⟨t,last,out⟩ := ret.accept pc done saved l r
  rw [TopCall.offerCost,mode,if_neg (by decide)] at last
  rw [eq] at out
  exact ⟨t,scan.trans last,
    ⟨out.pc,out.ret,out.flag,out.limbs,keep.regs.trans out.regs (by decide) (by decide),
      out.mem.trans keep.mem⟩,first,(out.regs _ (by decide)).trans pair.left,
    (out.regs _ (by decide)).trans pair.right,(out.regs _ (by decide)).trans pair.row,
    (out.regs _ (by decide)).trans pair.col⟩

theorem miss (code : TopBatch.BatchImage im b) (ret : TopCall.Code im b)
    (h : Ready s b ra m n) (none : NoRows (prepared s) m n) :
    ∃ t, Steps im s (missCost m n) (missCost m n) t ∧ Returned s t ra 0 (0,0) := by
  obtain ⟨u,k,run,_,keep,_,exit⟩ :=
    TopBatch.combine_root code (h.pc.trans (TopBatch.combinePC _).symm) h.root h.children
  rcases exit with ⟨_,cost,pc⟩ | ⟨i,j,pair,_,_⟩
  · subst k
    have here : u.pc = b + 0x5e0 := by
      rw [pc,TopBatch.miss,TopBatch.atPC,loc,BitVec.add_assoc]; rfl
    obtain ⟨t,last,out⟩ := ret.miss here (h.saved_after keep)
    exact ⟨t,run.trans last,out.pc,out.ret,out.flag,out.limbs,
      keep.regs.trans out.regs (by decide) (by decide),out.mem.trans keep.mem⟩
  · exact False.elim (none i pair.first.left j pair.first.right pair.first.hit)

#print axioms offer
#print axioms accept
#print axioms miss
end Alias29.U2752.HT3.Root
