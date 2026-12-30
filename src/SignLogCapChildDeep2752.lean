import SignLogCapChildRegions2752
import SignLogCapTailWord2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Matched (Table old)
open Signer.Scan.Lower (children)
open Signer.Scan.Stores.OwnerOffer (Entry)
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {s t u : MachineState} {n m j i : Nat} {a : BitVec 256} {b x : Word} {P : Word → Prop}

theorem deepOccupied (out : OwnerMatched.Inserted b j s u a n m) (agree : Agree u t)
    (heightEq : t.getMem 4376 = s.getMem 4376) (silent : Silent s t) (hi : (s.getReg .x4).toNat < 0x104000)
    (pool : Pool P) (oldSlots : ∀ k < n, P (old s k))
    (apart : ∀ x, P x → x.toNat+32 ≤ (TopHash.slot s).toNat ∨
      (TopHash.slot s).toNat+32 ≤ x.toNat) : OccupiedFrame P s t := by
  have mem (x : Word) (hx : P x) (d : Word) (hd : d.toNat ≤ 16) :
      t.getMem (x+d) = s.getMem (x+d) := by
    have valid := pool.entry x hx
    have sep := apart x hx
    unfold Entry at valid
    have pos := BitVec.toNat_add_of_lt (show x.toNat + d.toNat < 2^64 by omega)
    rw [agree.getMem]
    apply out.mem _ (by omega) (by intro eq; rw [eq] at pos; omega) (by omega)
    intro k hk eq
    have e := pool.entry _ (oldSlots k hk)
    have separate := pool.separate x hx _ (oldSlots k hk)
    unfold Entry at e
    have c : (24 : Word).toNat = 24 := rfl
    rw [eq,BitVec.toNat_add_of_lt (by omega)] at pos
    rcases separate with rfl|h|h <;> omega
  refine ⟨heightEq,silent.keep,?_,fun y hy => mem y hy 8 (by decide),fun y hy => mem y hy 16 (by decide)⟩
  intro y hy
  simpa only [add_zero] using mem y hy 0 (by decide)

def Held (P : Word → Prop) (s : MachineState) (i : Nat) (x : Word) :=
  EntryTree s i x ∧ Allocated P s i x ∧ LiveLeaves s i x

theorem Held.widen {Q : Word → Prop} (held : Held P s i x) (inc : ∀ z, P z → Q z) :
    Held Q s i x := by
  refine ⟨held.1,?_,held.2.2⟩
  have area := held.2.1
  clear held
  induction i generalizing x with
  | zero => exact inc x area
  | succ i ih =>
    rw [Allocated] at area ⊢
    exact ⟨inc x area.1,ih area.2.1,ih area.2.2⟩

theorem heldJoin {Q : Word → Prop} (out : OwnerMatched.Inserted b j s u a n m)
    (agree : Agree u t) (valid : Entry (TopHash.slot s)) (slot : Q (TopHash.slot s))
    (left : Held Q t i (s.getReg .x17)) (right : Held Q t i (s.getReg .x18)) :
    Held Q t (i+1) (TopHash.slot s) := by
  have l := left.1.basic.1.2.1
  have r := right.1.basic.1.2.1
  obtain ⟨data,eq,_⟩ := pairOutput out agree (by omega) (by omega)
  obtain ⟨tree,area⟩ := joined (j := i) valid slot data
    (by rw [eq]; exact ⟨left.1,left.2.1⟩) (by rw [eq]; exact ⟨right.1,right.2.1⟩)
  exact ⟨tree,area,by rw [LiveLeaves,eq]; exact ⟨left.2.2,right.2.2⟩⟩

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
