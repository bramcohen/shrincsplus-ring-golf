import SignLogA5QuarterPair2752

/-! See SignLogA5Half2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.HalfPath
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuMiss
open Uniform2752.Digest (Place)
open Issue (ownerStop)
open Cache (Slot Paired Meta addrOf halfSlot quarterSlot halfAddr quarterAddr credit)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 2800000

variable {h : Height} {L : Finset (Slot h)} {s t u v : MachineState} {hdr : Word} {p : Place}
  {o : Fin h.count} {i : Fin 2} {k : Fin 25} {l r : Fin 5}

def child (o : Fin h.count) (i j : Fin 2) (n : Fin 5) := quarter o.val i.val j.val n.val

def Linked (o : Fin h.count) (i : Fin 2) (k : Fin 25) (l r : Fin 5) (s : MachineState) :=
  Points o.val i.val k.val s (child o i 0 l) (child o i 1 r)

private theorem packed {w : MachineState}
    (a : QuarterPath.Returned o.val i.val k.val 0 l.val s w)
    (b : QuarterPath.Returned o.val i.val k.val 1 r.val w t) : Linked o i k l r t := by
  rw [Linked,Points,b.link,a.link]
  exact ⟨(extractWord32_replaceWord32_other _ _).2.trans (extractWord32_replaceWord32_same _ _).1,
    (extractWord32_replaceWord32_same _ _).2⟩

theorem linkBoth (q : Hash) (tag : Chain.Header p hdr)
    (data : MenuData h s t) (cache : Paired L s t) (cold : halfSlot o i k ∉ L)
    (a : Live o.val i.val k.val hdr s) (b : Live o.val i.val k.val hdr t)
    (pcA : s.pc = pc 9) (pcB : t.pc = pc 9)
    (kl : nonce s k.val 0 = l.val) (kr : nonce s k.val 1 = r.val) (hd : degree s 1 ≤ 7) :
    ∃ u v len M blocks,
      GoodBlocks q ownerStop (.leaf p) s u len blocks ∧ GoodBlocks q ownerStop (.leaf p) t v len blocks ∧
      Cache.blockCredit M + blocks = Cache.blockCredit L ∧
      Paired M u v ∧ L ⊆ M ∧ quarterSlot o i 0 l ∈ M ∧ quarterSlot o i 1 r ∈ M ∧
      halfSlot o i k ∉ M ∧ len + credit M ≤ 52 + credit L ∧
      u.pc = pc 61 ∧ v.pc = pc 61 ∧ Hold o.val i.val s u ∧ Hold o.val i.val t v ∧
      Linked o i k l r u ∧ Linked o i k l r v := by
  obtain ⟨x,y,n,N,f,one,two,firstDebit,mid,sub,live,still,price,leftA,leftB⟩ :=
    QuarterPath.pairedBlocks (j := 0) (n := l) q tag data cache cold a b pcA pcB kl hd
  have next := QuarterPath.heldData data a.ho leftA.hold leftB.hold
  have rightKey : nonce x k.val 1 = r.val :=
    (leftA.hold.mem.nonce_eq a.ho a.hk (by decide)).trans kr
  obtain ⟨u,v,m,M,g,three,four,secondDebit,last,more,right,free,cost,rightA,rightB⟩ :=
    QuarterPath.pairedBlocks (j := 1) (n := r) q tag next mid still (a.keep leftA.hold)
      (b.keep leftB.hold) leftA.next leftB.next rightKey
      (by rw [leftA.hold.mem.degree_eq]; exact hd)
  exact ⟨u,v,n+m,M,f+g,one.trans three,two.trans four,by omega,
    last,fun _ hx => more (sub hx),more live,right,free,by omega,rightA.next,rightB.next,
    leftA.hold.trans rightA.hold,leftB.hold.trans rightB.hold,
    packed (o := o) (i := i) (k := k) (l := l) (r := r) leftA rightA,
    packed (o := o) (i := i) (k := k) (l := l) (r := r) leftB rightB⟩

theorem linkMeta (a : Linked o i k l r s) (b : Linked o i k l r t)
    (hl : quarterSlot o i 0 l ∈ L) (hr : quarterSlot o i 1 r ∈ L) :
    Meta L (halfSlot o i k) (s.getMem (half o.val i.val k.val+48))
      (t.getMem (half o.val i.val k.val+48)) := by
  have ho : o.val < 64 := by have := Stores.Owner.Heap.width h; omega
  constructor
  · intro lt
    simp only [halfSlot] at lt
    omega
  · intro _ side
    cases side
    · have c := quarter_cell ho i.isLt (show 0 < 2 by decide) l.isLt
      exact ⟨_,hl,by simp only [quarterSlot]; omega,
        (congrArg (BitVec.zeroExtend 64) a.1).trans (c.load32.trans (quarterAddr o i 0 l).symm),
        (congrArg (BitVec.zeroExtend 64) b.1).trans (c.load32.trans (quarterAddr o i 0 l).symm)⟩
    · have c := quarter_cell ho i.isLt (show 1 < 2 by decide) r.isLt
      exact ⟨_,hr,by simp only [quarterSlot]; omega,
        (congrArg (BitVec.zeroExtend 64) a.2).trans (c.load32.trans (quarterAddr o i 1 r).symm),
        (congrArg (BitVec.zeroExtend 64) b.2).trans (c.load32.trans (quarterAddr o i 1 r).symm)⟩

#print axioms linkBoth
#print axioms linkMeta
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.HalfPath
