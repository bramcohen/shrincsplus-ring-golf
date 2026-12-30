import SignLogRetainedTopOrigin2752

/-! See SignLogRetainedTopArchive2752.md. -/
noncomputable section
namespace Alias29.U2752.SignerLog.HT3Walk
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch.Layout (start walkCapacity mono)
open HT3.Frames (capacity)
open TopBatch (read Valid w)
variable {r s t u v : MachineState} {hash : Hash} {j k n m a d p : Nat} {b : Word}
  {im : Image} {g : HT3.Loop.Layout} {xs : TopBatch.Items} {cost : ExecCost}
open Uniform2752.JoinLabel
open Signer.Scan.Attached.Route.LowerCall.Batch (mem_of_halves)
variable {x : Word}

theorem SlotEq.flip (eq : SlotEq s t x) : SlotEq t s x :=
  ⟨eq.lo.symm,eq.hi.symm,eq.links.symm,eq.tag.symm⟩

theorem TopArchive.read (old : TopArchive hash r s) (inv : Inventory s) (mem : t.mem = s.mem) :
    TopArchive hash r t := by
  apply old.advance inv
  intro k lo hi
  have keep (q : Word) : t.getMem q = s.getMem q := by simp only [MachineState.getMem,mem]
  exact SlotChange.sameRow inv lo hi (keep _) (fun q _ _ => keep q)

theorem TopArchive.cursor (old : TopArchive hash r s) (inv : Inventory s)
    (ptr : s.getReg .x4 = frame j) (hi : j < 824) (save : TopSeek.Write s t x) :
    TopArchive hash r t := by
  apply old.advance inv
  intro k lo hk
  apply SlotChange.sameRow inv lo hk
  · apply save.keep
    rw [stateAddr_frame ptr]
    exact agree_write hi (.inr ⟨k,hk,rfl⟩)
  · intro q low _
    have := (allocation hk).1
    apply save.keep
    rw [stateAddr_frame ptr]
    exact agree_write hi (.inl (by omega))

theorem TopArchive.oneRow (old : TopArchive hash r s) (inv : Inventory s)
    (hi : j < 824) (outside : OutsideRow s t j) (change : SlotChange hash r s t j) :
    TopArchive hash r t := by
  apply old.advance inv
  intro k kl kh
  by_cases ne : k = j
  · subst k; exact change
  exact SlotChange.other inv outside hi kl kh ne

theorem TopArchive.filter (old : TopArchive hash r s) (inv : Inventory s)
    (lo : 2 ≤ j) (hi : j < 824) (count : n ≤ cap j)
    (input : TopBatch.Tip s (node j) a n d)
    (done : TopBatch.FinishedTip b s t (node j) a n d) : TopArchive hash r t := by
  have out := input.out.symm.trans (inv.pool j lo hi).2.1
  rw [walkCapacity lo] at count
  have low := (allocation hi).1
  have high := (allocation hi).2
  apply old.oneRow inv hi
  · intro q l f away
    exact done.mem q (by omega) (by omega)
  apply SlotChange.sameRow inv lo hi
  · apply done.mem <;> rw [frame_nat (by omega)] <;> (try unfold node) <;> omega
  · intro q l h
    exact done.mem q (.inr (by unfold node; omega)) (.inl (by omega))

theorem childrenAt_of_rows (inv : Inventory t) (lo : 2 ≤ j) (hi : j < 412)
    (mem : InList t j x)
    (keep : ∀ q : Word, 0xc0000 ≤ q.toNat → q.toNat%8 = 0 → q.toNat+8 ≤ 0x4d7210 →
      (q.toNat+8 ≤ start j ∨ start j+68*capacity j ≤ q.toNat) →
      t.getMem q = v.getMem q) : ChildrenAt v t x := by
  intro i lt
  have kh : 2*j+i < 824 := by omega
  have child := inv.records j lo hi x mem i lt
  apply SlotEq.flip
  apply SlotEq.span inv (by omega) kh child
  intro q l al h
  obtain ⟨low,high⟩ := allocation kh
  exact (keep q (by omega) al (by omega) (apartRows (j := j) (k := 2*j+i) (by omega) l h)).symm

theorem childrenAt_of_outside (inv : Inventory t) (lo : 2 ≤ j) (hi : j < 412)
    (mem : InList t j x) (outside : OutsideRow v t j) : ChildrenAt v t x := by
  apply childrenAt_of_rows inv lo hi mem
  intro q l _ _ away
  exact outside q (by omega) (.inr (by unfold node; omega)) away

#print axioms SlotEq.flip
#print axioms TopArchive.read
#print axioms TopArchive.cursor
#print axioms TopArchive.oneRow
#print axioms TopArchive.filter
#print axioms childrenAt_of_rows
#print axioms childrenAt_of_outside
end Alias29.U2752.SignerLog.HT3Walk
end
