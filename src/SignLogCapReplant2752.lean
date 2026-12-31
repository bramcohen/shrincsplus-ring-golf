import SignLogCapForest2752

/-! See docs/reduction/SignLogCapReplant2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
open Signer.Scan.PathWire (owner profile)
open Signer.Scan.OwnerPath (top)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.Digest (Place)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2100000

variable {P : Word → Prop} {s t : MachineState} {l : Tree} {p : Place}
    {b : Bool} {xs ys : List RowLabel} {base alt d x : Word} {ps qs : Fin 128 → List Word}
    {ends other : Fin 128 → Word} {j : Nat} {k : Fin 128} {y : RowLabel}

theorem Allocated.root (a : Allocated P s j x) : P x := by
  cases j with
  | zero => exact a
  | succ _ => exact a.1

theorem Inserted.headPtr (ins : Inserted (.owner l) s t d)
    (lo : 0x104000 ≤ (alignToDword d).toNat)
    (node : s.getReg .x4 = (Site.owner l).childFrame b) (r : Bool) :
    Append.pointer (raised ((Site.owner l).returned t)) ((Site.owner l).childFrame r + 8) =
    Append.pointer s ((Site.owner l).childFrame r + 8) := by
  let q := alignToDword ((Site.owner l).childFrame r + 8)
  have high : q ≠ alignToDword d := by
    have low : q.toNat < 0x104000 := by unfold q; cases l <;> cases r <;> decide
    intro eq
    rw [eq] at low
    omega
  have low : q ≠ alignToDword (t.getReg .x4+4) := by
    rw [ins.regs .x4 (by decide),node]
    unfold q; cases l <;> cases b <;> cases r <;> decide
  have keep : (raised ((Site.owner l).returned t)).getMem q = s.getMem q := by
    change ((t.setReg .x16 (t.getReg .x8+32)).setWord32 (t.getReg .x4+4)
      ((t.getReg .x8+32).truncate 32)).getMem q = _
    refine Eq.trans (b := t.getMem q) ?_ ((congrFun ins.mem q).trans (MachineState.getMem_setMem_ne high))
    exact MachineState.getMem_setMem_ne low
  unfold Append.pointer
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,keep]

theorem Planted.replant (a : Planted P l p s b xs base ps ends)
    (opp : Planted P l p s (!b) ys alt qs other) (pool : Pool P)
    (node : s.getReg .x4 = (Site.owner l).childFrame b)
    (ins : Inserted (.owner l) s t (ends k))
    (tree : EntryTree s (top (Signer.Scan.PathWire.owner (profile p))) x)
    (area : Allocated P s (top (Signer.Scan.PathWire.owner (profile p))) x)
    (left : Bank (.owner l) ((Site.owner l).returned t) base (rowTag 0)
      (added ps k x) (moved ends k x) (xs ++ [y]))
    (right : Bank (.owner l) ((Site.owner l).returned t) alt (rowTag 0) qs other ys) :
    Planted P l p (raised ((Site.owner l).returned t)) b (xs ++ [y]) base
      (added ps k x) (moved ends k x) ∧
    Planted P l p (raised ((Site.owner l).returned t)) (!b) ys alt qs other := by
  have frame := ins.treeFrame pool (a.cells k) node
  have keep := ins.headPtr (pool.link (a.cells k)).1 node
  refine ⟨⟨(keep b).trans a.ptr,left.raised,a.trees.add frame k tree area,?_⟩,
    ⟨(keep (!b)).trans opp.ptr,right.raised,opp.trees.move frame,opp.cells⟩⟩
  intro i
  unfold moved
  split
  · exact .inr ⟨x,area.root,rfl⟩
  · exact a.cells i

end Alias29.U2752.LogHeads.Bucket.Site
