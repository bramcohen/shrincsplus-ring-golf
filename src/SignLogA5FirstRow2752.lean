import SignLogA5DeepPair2752

/-! See SignLogA5DeepRow2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Deep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Stores (atByte)
open Stores.Owner (Height framePtr)
open TopSeek
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

variable {h : Height} {s t u v : MachineState} {j n k i r : Nat}

open Stores.Owner.Heap (Active Waiting Drawn bump menu_update beginAt)
open Attached.Route (height)
open Uniform2752.Digest (Place)
variable {q : Hash} {a b : MachineState}

def parentIndex (h : Height) := h.count/2
def firstCounts (h : Height) := bump (fun _ => 0) h.count 1

theorem resumeReady (tip : FirstTip h a s) (vac : Vacant h a)
    (e : Alias29.U2752.Signer.OwnerMenu.Entry s h.tip (Stores.Owner.Heap.baseAt h.count) (beginAt s h.count) 0)
    (out : Alias29.U2752.Signer.OwnerMenu.Result q s u t h.tip (Stores.Owner.Heap.baseAt h.count) (beginAt s h.count) 0) :
    Active h t (firstCounts h) ∧ Ready h t (parentIndex h) 0 ∧
      Drawn (firstCounts h) (parentIndex h) 0 := by
  have width := Stores.Owner.Heap.width h
  have lo : 1 ≤ parentIndex h := by cases h <;> decide
  have hi : parentIndex h < h.count := by cases h <;> decide
  have src : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.source (parentIndex h) 0 = h.count := by cases h <;> rfl
  have v := vac.root.ready.active.kept tip.toKept
  have update := menu_update (j := h.count) (by omega) e out
  have active : Active h t (firstCounts h) :=
    ⟨v.toInventory.append update (by omega) (by omega) tip.room,out.ports.state,
      (out.saved _ (by decide)).trans v.root,(out.saved _ (by decide)).trans v.pass,
      ⟨out.ports.mode,out.ports.src,out.ports.len,out.ports.dst,out.divisor.trans v.ports.radix⟩⟩
  have wait := (vac.waiting _ lo hi).kept tip.toKept
  have change : Stores.Owner.Heap.Update s t (Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.source (parentIndex h) 0) 1 := by
    rw [src]; exact update
  obtain ⟨step,draw⟩ := wait.fulfilled change lo
  rw [src] at draw
  have link := (active.cells h.count (by omega) (by omega)).parent
  refine ⟨active,⟨active.row lo hi step draw.available (Nat.zero_le _),?_,?_,?_⟩,draw⟩
  · rw [out.pc,Alias29.U2752.Signer.OwnerTip.dispatch,v.pass,if_pos rfl]
    cases h <;> rfl
  · rw [src,out.saved _ (by decide),tip.ptr]
  · rw [src]; exact link

structure Restarted (h : Height) (s t : MachineState) : Prop where
  before : Ready h s (parentIndex h) 0
  out : Alias29.U2752.Signer.Scan.Stores.Owner.Lazy.Advanced h (linked h s) t (parentIndex h) 0 0
  active : Active h t (firstCounts h)
  waiting : Waiting t (firstCounts h) (parentIndex h) 1

theorem emptyScan (ready : Ready h s (parentIndex h) 0)
    (inv : Active h s (firstCounts h)) (draw : Drawn (firstCounts h) (parentIndex h) 0) :
    ∃ t, Steps image s 24 24 t ∧ Restarted h s t := by
  have deep : 1 < parentIndex h := by cases h <;> decide
  have hi : parentIndex h < h.count := by cases h <;> decide
  have no : Plan s (parentIndex h) 0 0 none := by
    intro i small
    exact False.elim (Nat.not_lt_zero i small)
  obtain ⟨t,run,out⟩ := fresh ready.row deep ready.pc ready.child ready.link no
  exact ⟨t,run,ready,out,out.active inv (by omega) hi,draw.advance out (rowLink h ready.row)⟩

end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Deep

namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
open Stores.Owner.Heap (beginAt)
open Deep (Restarted parentIndex)
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 24000

theorem Front.firstRow {x : Paid} {a b d w u z s t : MachineState} {y n : ℕ}
    (f : Front x d w y u z a b) (back : FirstReturn x a b s t n) :
    ∃ l r, OwnerWalk x.h x.p s t l r 24 ∧ Restarted (height x.p) s l ∧
      Restarted (height x.p) t r ∧ 24 ≤ n := by
  obtain ⟨i,j,M,_,left,right,start,out,rank⟩ := back.tips
  obtain ⟨A,B,_⟩ := f.coldPair left right
  obtain ⟨l,r,X,Y,_⟩ := out.calls
  rw [← start] at Y
  obtain ⟨v,ready,draw⟩ := Deep.resumeReady left f.vacant.1 A.entry X
  obtain ⟨v',ready',draw'⟩ := Deep.resumeReady right f.vacant.2 B.entry Y
  obtain ⟨s',one,P⟩ := Deep.emptyScan ready v draw
  obtain ⟨t',two,Q⟩ := Deep.emptyScan ready' v' draw'
  have first : Deep.Outcome (height x.p) s s' (parentIndex (height x.p)) 0 0 none := P.out
  have second : Deep.Outcome (height x.p) t t' (parentIndex (height x.p)) 0 0 none := Q.out
  have hi : parentIndex (height x.p) < 128 := by cases height x.p <;> decide
  refine ⟨s',t',Deep.pair x.h x.p hi one two first second,P,Q,?_⟩
  rw [rank,firstRank]
  have : 24 ≤ ownerAllowance - (height x.p).descent - 264 - 267*4480 :=
    by cases height x.p <;> decide
  omega

#print axioms Deep.resumeReady
#print axioms Deep.emptyScan
#print axioms Front.firstRow
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
