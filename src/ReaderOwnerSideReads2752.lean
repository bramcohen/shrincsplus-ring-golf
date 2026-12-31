import ReaderOwnerGrowth2752

/-! The two comparisons for one selected key. See NonceSideReads2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuMiss (nonce degree quarter serial parent)
open Signer.MenuChain (spec)
open Uniform2752.Digest (Place)
open Cache (Slot Paired Growth quarterSlot quarterAddr copies)
open QuarterPath (Arm)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

variable {h : Height} {L M : Finset (Slot h)} {s t u v : MachineState}
  {q g : Hash} {p : Place} {o : Fin h.count} {i : Fin 2} {k : Fin 25}

structure SideReads (q g : Hash) (p : Place) (o : Fin h.count) (i : Fin 2) (k : Fin 25)
    (L : Finset (Slot h)) (s t : MachineState) : Prop where
  high : Stores.Menu.High s t
  degrees : Stores.Menu.Degrees t
  arm : ∀ {a b u v : MachineState} {H : Word} {j : Fin 2} {n : Fin 5},
    KeptCopy s a → KeptCopy t b → Chain.Header p H → nonce a k.val j.val = n.val →
    Arm o.val i.val k.val j.val n.val H a u → Arm o.val i.val k.val j.val n.val H b v →
    (spec g v H (serial o.val i.val j.val) (degree b 1) n.val).1 =
    (spec q u H (serial o.val i.val j.val) (degree a 1) n.val).1
  link : ∀ {M : Finset (Slot h)} {a b u v : MachineState} {H : Word} {l r : Fin 5},
    Growth q p L M s a → Paired M a b → Chain.Header p H →
    nonce a k.val 0 = l.val → nonce a k.val 1 = r.val →
    quarterSlot o i 0 l ∈ M → quarterSlot o i 1 r ∈ M →
    HalfPath.Linked o i k l r a → HalfPath.Linked o i k l r b →
    u.mem = a.mem → v.mem = b.mem →
    u.getReg .x6 = quarter o.val i.val 0 l.val → u.getReg .x7 = quarter o.val i.val 1 r.val →
    v.getReg .x6 = quarter o.val i.val 0 l.val → v.getReg .x7 = quarter o.val i.val 1 r.val →
    (spec g v H (parent o.val i.val) (degree b 0) 0).1 =
    (spec q u H (parent o.val i.val) (degree a 0) 0).1

theorem SideReads.move (d : SideReads q g p o i k L s t) (l : KeptCopy s u)
    (r : KeptCopy t v) (growth : Growth q p L M s u) : SideReads q g p o i k M u v := by
  refine ⟨?_,d.degrees.keep (r.inputs 5120 (by decide)),?_,?_⟩
  · intro z hz
    exact (r.inputs z (by omega)).trans ((d.high z hz).trans (l.inputs z (by omega)).symm)
  · intro a b x y H j n f e
    exact d.arm (H := H) (u := x) (v := y) (j := j) (n := n) (copies l f) (copies r e)
  · intro N a b x y H m n step
    exact d.link (H := H) (u := x) (v := y) (b := b) (l := m) (r := n) (growth.trans step)

theorem SideReads.single (d : MenuData h s t) : SideReads q q p o i k L s t := by
  refine ⟨d.high,d.degrees,?_,?_⟩
  · intro a b x y H j n f e _ _ left right
    have ho : o.val < 64 := by have := Stores.Owner.Heap.width h; omega
    have labels := QuarterPath.heldData (d.move f e) ho left.hold right.hold
    obtain ⟨xl,xr⟩ := labels.loads o.isLt i.isLt j.isLt
    exact Chain.sameRoot (s := x) (t := y) q H _ _ _ _
      (by rw [left.left,right.left]; exact xl) (by rw [left.right,right.right]; exact xr)
  · intro N a b x y H m n _ cache _ _ _ hl hr _ _ mx my lx rx ly ry
    have pair : Paired N x y := cache.move
      (Cache.Keep.region _ (fun z _ _ => congrFun mx z))
      (Cache.Keep.region _ (fun z _ _ => congrFun my z))
    have ll := (pair.live _ hl).root
    have rr := (pair.live _ hr).root
    rw [quarterAddr] at ll rr
    exact Chain.sameRoot (s := x) (t := y) q H _ _ _ _
      (by rw [lx,ly]; exact ll) (by rw [rx,ry]; exact rr)

#print axioms SideReads.move
#print axioms SideReads.single
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
