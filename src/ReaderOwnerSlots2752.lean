import ReaderOwnerCache2752
import SignLogA5CacheReads2752

/-! See ReaderOwnerSlots2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
open Alias29.U2752.Signer.Scan
open Stores.Owner (Height)
open Signer.MenuMiss (row degree serial parent)
open Signer.MenuChain (load spec Done Triple)
open Uniform2752.Digest (Place)
open Reveal.Opening (Row)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {h : Height} {L : Finset (Slot h)} {s a b c : MachineState}
  {q : Hash} {p : Place} {o u : Fin h.count} {i j v w : Fin 2} {k m : Fin 25}
  {l r : Fin 5} {H : Word}

def Loaded (q : Hash) (H : Word) (B d n : ℕ) (s : MachineState) (ptr : Word)
    (X Y : Triple) : Prop :=
  ∃ c : MachineState, load c (c.getReg .x6) = X ∧ load c (c.getReg .x7) = Y ∧
    load s ptr = (spec q c H B d n).1 ∧ load s (ptr+24) = (spec q c H B d n).2

theorem quarterUnique (eq : quarterSlot o i j l = quarterSlot u v w r) :
    o = u ∧ i = v ∧ j = w ∧ l = r := by
  have e := congrArg (fun z : Slot h => z.2.val) eq
  simp only [quarterSlot] at e
  exact ⟨congrArg Prod.fst eq,Fin.ext (by omega),Fin.ext (by omega),Fin.ext (by omega)⟩

theorem halfUnique (eq : halfSlot o i k = halfSlot u v m) :
    o = u ∧ i = v ∧ k = m := by
  have e := congrArg (fun z : Slot h => z.2.val) eq
  simp only [halfSlot] at e
  exact ⟨congrArg Prod.fst eq,Fin.ext (by omega),Fin.ext (by omega)⟩

theorem distinctSlots : quarterSlot o i j l ≠ halfSlot u v k := by
  intro eq
  have e := congrArg (fun z : Slot h => z.2.val) eq
  simp only [quarterSlot,halfSlot] at e
  omega

theorem copyDegrees (cp : KeptCopy a b) (n : ℕ) : degree b n = degree a n := by
  rw [degree,degree,cp.inputs 5120 (by decide)]

theorem copyMenu (h : Height) (cp : KeptCopy a b) : MenuData h a b := by
  have refl : SameLabels h.value.toNat a a := fun _ _ _ _ => rfl
  have idCopy : KeptCopy a a := ⟨fun _ _ => rfl,fun _ _ _ => rfl⟩
  exact ⟨refl.move (by cases h <;> decide) idCopy cp,fun z hz => cp.inputs z (by omega),
    fun n _ => copyDegrees cp n⟩

theorem History.quarterRead (history : History q p a L s) (tag : Chain.Header p H)
    (live : quarterSlot o i j l ∈ L) :
    let ptr := addrOf (quarterSlot o i j l)
    let P := Signer.MenuMiss.row o.val i.val j.val
    Loaded q H (serial o.val i.val j.val) (degree a 1) l.val s ptr
      (load a P) (load a (P+32)) ∧ (s.getWord32 (ptr+48)).toNat = l.val := by
  rcases history.born _ live with e|e
  · obtain ⟨u,v,w,r,t,hdr,b,c,d,eq,head,cp,arm,out,keep⟩ := e
    obtain ⟨eu,ev,ew,er⟩ := quarterUnique eq
    subst u
    subst v
    subst w
    subst r
    have hh : hdr = H := BitVec.eq_of_toNat_eq (head.trans tag.symm)
    subst hdr
    have ho : o.val < 64 := by have := Stores.Owner.Heap.width h; omega
    have all := copies cp (QuarterPath.copy arm.hold.mem ho)
    obtain ⟨left,right⟩ := (copyMenu h all).loads o.isLt i.isLt j.isLt
    rw [copyDegrees cp] at out
    refine ⟨⟨c,?_,?_,keep.root.trans out.root,keep.mark.trans out.mark⟩,?_⟩
    · rw [arm.left]
      exact left
    · rw [arm.right]
      exact right
    · have read := quarter_word32 (cell (quarterSlot o i j l)) s false
      simp only [Bool.false_eq_true,if_false,BitVec.add_zero] at read
      change (s.getWord32 (addrOf (quarterSlot o i j l)+48)).toNat = l.val
      rw [read,keep (Signer.MenuMiss.w 48) (by decide),out.links,quarterAddr,arm.low,
        Signer.MenuMiss.w,BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_ofNat]
      omega
  · obtain ⟨_,_,_,_,_,_,_,_,_,eq,_⟩ := e
    exact (distinctSlots eq).elim

#print axioms quarterUnique
#print axioms halfUnique
#print axioms distinctSlots
#print axioms copyDegrees
#print axioms copyMenu
#print axioms History.quarterRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache
