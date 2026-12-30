import ReaderOwnerWire2752
import ReaderOwnerTickets2752
import SignLogCapChildLists2752

/-! Transfer both indexed halves. See ReaderOwnerIndexed2752.md. -/
noncomputable section
namespace Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (quarterValue halfValue tipValue)
open Alias29.U2752.Signer (MenuChain MenuMiss)
open Alias29.U2752.Signer.Scan.Stores.Menu (High Rom)
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows (selectByte)
open Alias29.U2752.SignerLog (Keys)
open Alias29.Shortage (Ans)
open Alias29.U2752 (legacy2752)
open Uniform2752.Digest (Place)
open Uniform2754.Calls (Width halves)
open Uniform2754.Calls.Wire (tickets rootCount rootTickets)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

def LoadsAt (s : MachineState) (L : Inputs) : Prop :=
  ∀ (o : Fin 64) (b e : ℕ), b < 2 → e < 2 →
    ∀ j : Fin 256, j.val = 4*o.val+2*b+e →
      Represents (MenuChain.load s (MenuMiss.row o.val b e)) (L j).1 ∧
      Represents (MenuChain.load s (MenuMiss.row o.val b e + 32)) (L j).2

variable {p : Place} {f : Hash} {a : Atom → Ans} {s : MachineState} {L : Inputs}
    {input : ShrincsGolf.Input legacy2752.sizes .sign}

theorem nonceByte (k e : ℕ) :
    MenuMiss.nonce s k e = Rom.byte s (2*k+e) := by
  rw [MenuMiss.nonce,MenuMiss.table,MenuMiss.add,Nat.add_assoc] <;> rfl

theorem selectedByte (k e : ℕ) :
    selectByte s k e = Rom.byte s (2*k+e) := by
  rw [selectByte,Nat.add_assoc] <;> rfl

theorem quarterRep (read : ReadsAtoms p f a) (pos : (s.getMem 4320).toNat = Keys.pos p)
    (loads : LoadsAt s L) (o : Fin 64) {b e : ℕ} (hb : b < 2) (he : e < 2)
    (j : Fin 256) (hj : j.val = 4*o.val+2*b+e)
    {k : ℕ} {n : Fin 5} (ticket : Rom.byte s (2*k+e) = n.val) :
    Represents (quarterValue f s o.val b e k).1 (quarterEnd a L j n) := by
  obtain ⟨left,right⟩ := loads o b e hb he j hj
  have eq : MenuMiss.serial o.val b e = siteBase 1 j := by
    rw [MenuMiss.serial,siteBase,hj]
    change _ = 256 + _ + 1 * 2^26
    omega
  rw [quarterValue,nonceByte,ticket]
  exact chainRep read pos eq (MenuMiss.degree s 1) n left right

theorem halfRep (read : ReadsAtoms p f a) (pos : (s.getMem 4320).toNat = Keys.pos p)
    (loads : LoadsAt s L) (high : High (initialState legacy2752 .sign input) s)
    (w : Width) (o : Fin 64) (b : ℕ) (hb : b < 2) (k : Fin (halves w)) :
    Represents (halfValue f s o.val b k.val).1
      (halfEnd a L w (2*o.val+b) (by omega) k) := by
  obtain ⟨l,r⟩ := Rom.half_read high w k
  have left := quarterRep read pos loads o hb (show 0 < 2 by decide)
    ⟨2*(2*o.val+b),by omega⟩ (by dsimp; omega) (k := k.val) (n := (tickets w k).1) l
  have right := quarterRep read pos loads o hb (show 1 < 2 by decide)
    ⟨2*(2*o.val+b)+1,by omega⟩ (by dsimp; omega) (k := k.val) (n := (tickets w k).2) r
  have eq : MenuMiss.parent o.val b = siteBase 0 ⟨2*o.val+b,by omega⟩ := by
    change o.val*2^15+b*2^14+256 = 256+(2*o.val+b)*2^14+0*2^26
    omega
  exact chainRep read pos eq (MenuMiss.degree s 0) 0 left right

theorem selectedRep (read : ReadsAtoms p f a) (pos : (s.getMem 4320).toNat = Keys.pos p)
    (loads : LoadsAt s L) (high : High (initialState legacy2752 .sign input) s)
    (w : Width) (o : Fin 64) (k : Fin (rootCount w)) :
    Represents (halfValue f s o.val 0 (selectByte s k.val 0)).1 (selectedPair a L w o k).1 ∧
    Represents (halfValue f s o.val 1 (selectByte s k.val 1)).1 (selectedPair a L w o k).2 := by
  obtain ⟨l,r⟩ := Rom.root_read high w k
  rw [selectedByte,selectedByte,Nat.add_zero,l,r]
  exact ⟨halfRep read pos loads high w o 0 (by decide) (rootTickets w k).1,
    halfRep read pos loads high w o 1 (by decide) (rootTickets w k).2⟩

theorem selectedRead (read : ReadsAtoms p f a) (pos : (s.getMem 4320).toNat = Keys.pos p)
    (loads : LoadsAt s L) (high : High (initialState legacy2752 .sign input) s)
    (w : Width) (o : Fin 64) (k : Fin (rootCount w)) :
    tipValue f s o.val (selectByte s k.val 0) (selectByte s k.val 1) =
      labelDec (a (.tip o (selectedPair a L w o k).1 (selectedPair a L w o k).2)) := by
  obtain ⟨l,r⟩ := selectedRep read pos loads high w o k
  exact tipRead read pos o l r

#print axioms nonceByte
#print axioms selectedByte
#print axioms quarterRep
#print axioms halfRep
#print axioms selectedRep
#print axioms selectedRead
end Uniform2752.GiveUp.LogRows.Orders.OwnerModel
end
