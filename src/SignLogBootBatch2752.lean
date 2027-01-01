import SignLogBootTransfer2752

/-! Interpret the two physical child arrays at each batch insertion.
See SignLogBootOccupied2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch.Layout (start walkCapacity)
open HT3.Frames (capacity)
open TopBatch (read w)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {s t : MachineState} {j p m : Nat} {b : Word} {im : Image}
  {g : HT3.Loop.Layout} {ys : TopBatch.Items} {cc : ExecCost}

def BatchData (s t : MachineState) (g : HT3.Loop.Layout) (cc : ExecCost) : Prop :=
  ∀ i : Nat, i < g.r + cc.blocks →
    let x := w (g.a+32*i)
    (i < g.r → ∀ k : Word, k = 0 ∨ k = 8 ∨ k = 16 → t.getMem (x+k) = s.getMem (x+k)) ∧
    (g.r ≤ i → ∃ l < g.m, ∃ r < g.n,
      (Signer.TopTokens.child (t.getMem x) (t.getMem (x+8))).toNat < 131 * 2^120 ∧
      Signer.SaveTop.ptr (t.getMem (x+16)) 0 = w (read s (g.row l)) ∧
      Signer.SaveTop.ptr (t.getMem (x+16)) 1 = w (read s (g.col r)))

theorem Inventory.children (inv : Inventory s) (lo : 2 ≤ j) (hi : j < 412)
    (kids : g.kids = node (2*j)) (input : HT3.Loop.Input g p m s) :
    (∀ i < g.m, InList s (2*j) (w (read s (g.row i)))) ∧
    (∀ i < g.n, InList s (2*j+1) (w (read s (g.col i)))) := by
  have left : read s (node (2*j)+48) = g.l := by rw [← kids,input.leftStart]
  have stop : read s (node (2*j)+52) = g.l+4*g.m := by rw [← kids,input.leftEnd] <;> rfl
  have right : read s (node (2*j+1)+48) = g.q := by
    rw [show node (2*j+1)+48 = g.kids+112 by rw [kids]; unfold node; omega,input.rightStart]
  have last : read s (node (2*j+1)+52) = g.q+4*g.n := by
    rw [show node (2*j+1)+52 = g.kids+116 by rw [kids]; unfold node; omega,input.rightEnd] <;> rfl
  constructor
  · intro i lt
    have h := inv.outputs (2*j) (by omega) (by omega) i (by omega)
    rw [left] at h
    exact h
  · intro i lt
    have h := inv.outputs (2*j+1) (by omega) (by omega) i (by omega)
    rw [right] at h
    exact h

theorem Inventory.batchPayload (inv : Inventory s) (lo : 2 ≤ j) (hi : j < 412)
    (kids : g.kids = node (2*j)) (input : HT3.Loop.Input g p m s)
    (data : BatchData s t g cc) (first : listStart s j = g.a)
    (stop : listEnd s j = g.a + 32*g.r) (i : Nat) (lt : i < g.r+cc.blocks)
    (x : Word) (pos : x.toNat = g.a + 32*i) : Payload s t j x := by
  have eq : w (g.a+32*i) = x := by
    apply BitVec.eq_of_toNat_eq
    rw [← pos,w_nat x.isLt]
  have proof := data i lt
  dsimp only at proof
  rw [eq] at proof
  by_cases old : i < g.r
  · exact inv.oldPayload lo (by omega) ⟨i,by omega,by omega⟩ (proof.1 old)
  obtain ⟨l,ll,r,rr,val,left,right⟩ := proof.2 (by omega)
  have children := inv.children lo hi kids input
  refine ⟨val,fun h => False.elim (by omega),?_⟩
  intro _ z hz
  rcases (show z = 0 ∨ z = 1 by omega) with rfl|rfl
  · rw [left]; exact children.1 l ll
  · rw [right]; exact children.2 r rr

theorem Inventory.batch (inv : Inventory s) (lo : 2 ≤ j) (hi : j < 412)
    (site : g.f = node j) (kids : g.kids = node (2*j)) (capEq : g.cap = cap j)
    (maxR : g.r ≤ cap j) (input : HT3.Loop.Input g p m s)
    (done : HT3.Loop.Batch im b g p m s t ys cc) (data : BatchData s t g cc) :
    Inventory t := by
  have hj : j < 824 := by omega
  have pool := (inv.pool.batch lo hj site input done).1
  have first : listStart s j = g.a := by rw [← readStart s hj,← site,input.start]
  have stop : listEnd s j = g.a+32*g.r := by rw [← readEndAt s hj,← site,input.endEq]
  have endEq : listEnd t j = g.a+32*(g.r+cc.blocks) := by
    rw [← readEndAt t hj,← site,done.endEq]
  have startEq := (inv.pool.sameStart pool lo hj).trans first
  have beginEq := (inv.pool.first lo hj).symm.trans first
  have out := input.out
  rw [site,(inv.pool j lo hj).2.1] at out
  have len := done.blocks
  refine inv.oneRow pool lo hj ?_ ⟨by omega,by omega,?_,outputsBatch inv.pool lo hj site input done,?_⟩
  · intro q low frame away
    rw [walkCapacity lo] at capEq
    exact done.memory input.toBounds q (by omega) (by rw [site]; omega) (by omega)
  · rw [← site,done.used]
    have same := (pool j lo hj).2.2.trans (inv.pool j lo hj).2.2.symm
    rw [site,same,← site,input.stop]
    have size := (survivors_le ys).trans done.size
    omega
  · rintro x ⟨i,pos,room⟩
    exact inv.batchPayload lo hi kids input data first stop i (by omega) x (by omega)

#print axioms Inventory.children
#print axioms Inventory.batchPayload
#print axioms Inventory.batch
end Alias29.U2752.SignerLog.HT3Walk
