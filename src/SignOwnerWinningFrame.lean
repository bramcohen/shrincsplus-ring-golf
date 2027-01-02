import SignOwnerWinner
import SignOwnerRootFrame
import SignOwnerReturned

/-! The final child, the partner scans and the paid callbacks all
retain the ring selectors, decoded owner fields, path cursor, packer
input buffer and modulus tables. -/
namespace Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.Digest (Place)
open PathWire (Header)
set_option autoImplicit false
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

variable {s t u d old : MachineState} {h : Tree} {q : Hash} {p : Place} {a : BitVec 256}
  {g : HT3.Loop.Layout} {ys : TopBatch.Items} {parent m r blocks cycles : Nat}

/-- The two ring selectors live in the low range with the decoded
row and height. The profile and cursor are the next two words after
the refusal counter. -/
def Retains (s t : MachineState) :=
  ∀ x : Word, x.toNat < 0x18f8 ∨ (0x1900 ≤ x.toNat ∧ x.toNat < 0x2000) ∨
    (0x70000 ≤ x.toNat ∧ x.toNat < 0x100000) ∨ 0xff6000 ≤ x.toNat →
    t.getMem x = s.getMem x

theorem Retains.refl (s : MachineState) : Retains s s := fun _ _ => rfl

theorem Retains.trans (a : Retains s t) (b : Retains t u) : Retains s u :=
  fun x hx => (b x hx).trans (a x hx)

theorem Untouched.retains (keep : Untouched s t) : Retains s t := by
  intro x hx
  refine keep x ⟨?_,?_,?_,?_⟩ ?_
  · unfold OwnerOffer.Outside
    omega
  · omega
  · omega
  · rintro rfl
    exact absurd hx (by decide)
  · rintro rfl
    exact absurd hx (by decide)

/-- The output array cannot reach the path table. The 32-byte
record allocation provides the necessary capacity bound. -/
theorem Last.retains (last : Last h g parent m r s)
    (out : OwnerLoop.Batch q h.seek 90 g parent m s t ys blocks cycles) :
    Retains s t := by
  have room := last.input.space
  have high := last.high
  have fits : g.d+4*g.cap ≤ 0xff6000 := by omega
  intro x hx
  apply last.memory out
  omega

def Retains.records (keep : Retains s t) (f : Attached.Route.Records p a old d s) :
    Attached.Route.Records p a old d t := by
  refine f.move (fun x lo hi => keep x (.inr (.inr (.inl (by omega))))) ?_
  intro x hx
  apply keep
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl <;> decide

theorem Retains.header (keep : Retains s t) (data : Header s) : Header t := by
  refine data.move (data.table.transfer (fun x lo _ => keep x (.inr (.inr (.inr (by omega)))))) ?_
  intro x hx
  apply keep
  rcases hx with rfl|rfl <;> decide

/-- Both opening selectors keep their actual byte values. -/
theorem Retains.selector (keep : Retains s t) (i : Reveal.Opening.Row) :
    t.getByte i.slot = s.getByte i.slot := by
  rw [MachineState.getByte,keep _ (by cases i <;> decide)]
  rfl

theorem Retains.triple (keep : Retains s t) (i : Nat) (hi : i < 180) :
    PackValue.triple t.mem i = PackValue.triple s.mem i := by
  have base : (PackValue.addr i).toNat = 0x70000 + 24*i := by
    rw [PackValue.addr,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have equal (k : Word) (hk : k.toNat ≤ 16) :
      t.getMem (PackValue.addr i+k) = s.getMem (PackValue.addr i+k) := by
    apply keep
    rw [BitVec.toNat_add,base,Nat.mod_eq_of_lt (by omega)]
    omega
  have low : t.getMem (PackValue.addr i) = s.getMem (PackValue.addr i) := keep _ (by omega)
  unfold MachineState.getMem at low equal
  rw [PackValue.triple,PackValue.triple,low,equal 8 (by decide),equal 16 (by decide)]

end Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Batch
