import SignLogCapChildTreePrepared2752
import SignLogCapChildNamedPack2752

/-! See docs/reduction/SignLogCapChildNamedPackets2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders (TreeModel lowBits stopStep)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
open Alias29.Shortage (Ans)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinHeader joinValue tipValue)
open ShrincsGolfCandidate.S2795.Wire (mkQuery packWords packWords_toNat)
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Digest (Place)
open Uniform2754.Calls
open Alias29.U2752.SignerLog
open Signer.MenuChain (Triple)
set_option exponentiation.threshold 600
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {p : Place} {x y : Endpoint} {l r : Triple} {s : MachineState} {g : Hash}

open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (joinWords)

theorem mergePacked (p : Place) (pos : Word) (hp : pos.toNat = Keys.pos p)
    (k : Fin 5) (i : Fin 32) (u v : RowLabel) :
    packed (joinWords (BitVec.ofNat 64 (6*2^8 + k.val*2^28 + i.val*2^16)) pos (u,v)) =
      (Atom.merge k i u v).code p := by
  have hx : (Wire.hi (widen u)).val = 0 := Nat.div_eq_of_lt u.isLt
  have hy : (Wire.hi (widen v)).val = 0 := Nat.div_eq_of_lt v.isLt
  have lx : (Wire.lo (widen u)).val = u.val := Nat.mod_eq_of_lt u.isLt
  have ly : (Wire.lo (widen v)).val = v.val := Nat.mod_eq_of_lt v.isLt
  have hh : 6*2^8 + k.val*2^28 + i.val*2^16 < 2^64 := by
    have := k.isLt
    have := i.isLt
    omega
  have limbs (w : RowLabel) : w.val % 2^64 + w.val / 2^64 % 2^64 * 2^64 = w.val := by
    have := w.isLt
    omega
  simp only [packed,joinWords,BitVec.toNat_ofNat,Atom.code,
    Wire.upper,Wire.header,Wire.second,hx,hy,lx,ly,hp,Nat.mod_eq_of_lt hh,
    show (0 : Word).toNat = 0 from rfl]
  change _ = 6*2^8 + i.val*2^16 + k.val*2^28 + 0*2^40 + 0*2^41 +
    Keys.pos p*2^64 + u.val*2^128 + v.val*2^256
  conv =>
    rhs
    rw [← limbs u,← limbs v]
  ring

theorem merges {a : Atom → Ans} (ok : Agrees p g a) (h : Height)
    (pos : Word) (hp : pos.toNat = Keys.pos p) {Q : Type} (e : Atom ↪ Q) (z : Q → Ans)
    (link : ∀ q, z (e q) = a q) : FixedTree.Merges h e g pos z := by
  intro j k i r pair
  obtain ⟨u,v⟩ := pair
  have lev : h.value.toNat-1-j.log2 = k := by have := r.levels; omega
  have off : j-2^j.log2 = i := by have := r.offset; omega
  rw [link,ok,joinValue,joinHeader,lev,off]
  have same := queryEq _ _ (mergePacked p pos hp ⟨k,by have := r.bound.1; omega⟩ ⟨i,r.slot⟩ u v)
  exact congrArg (fun q => labelDec (g q)) same.symm

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.NamedCalls
end
