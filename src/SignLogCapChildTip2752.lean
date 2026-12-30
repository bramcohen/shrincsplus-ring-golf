import SignLogCapChildPacket2752
import SignLogCapChildTwin2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores
open Signer.OwnerMenu (reply args Result)
open Signer.OwnerTip (w read)
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false

theorem lowByte (a : BitVec 256) :
    (Cached.low a &&& 255#64).toNat = (decoded a).val % 256 := by
  rw [BitVec.toNat_and, (limbs a).1, BitVec.toNat_ofNat]
  change ((decoded a).val % 2^64 &&& (2^8-1)) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 2^8 ∣ 2^64)]
  rfl

theorem tipStored {q : Hash} {entry s u t : MachineState} {f a n o k₀ k₁ : Nat}
    {x y p : Word} {xs : List RowLabel}
    (r : Result q s u t p f a n) (clear : s.getReg .x26 = 0)
    (pos : u.getMem 4320 = entry.getMem 4320) (owner : (args s f a n).owner = BitVec.ofNat 64 o)
    (left : Certified u (Cached.ptr (args s f a n) s 0) (halfValue q entry o 0 k₀) x)
    (right : Certified u (Cached.ptr (args s f a n) s 1) (halfValue q entry o 1 k₁) y)
    (ok : xs.Nodup) (live : n < xs.length)
    (older : ∀ j (hj : j < n), Record s (w (a+32*j)) (xs[j]'(lt_trans hj live)))
    (current : tipValue q entry o k₀ k₁ = xs[n]) :
    Record t (w (a+32*n)) xs[n] ∧ read t (a+32*n+24) = xs[n].val % 256 ∧
      read t (a+32*n+28) = 0 ∧ t.getReg .x26 = 0 ∧ read t (f+4) = a+32*n+32 ∧
      t.getMem 0x2008 = s.getMem 4320 := by
  have eq := (tip_eq pos owner left right).trans current
  have noneFound := noTwin ok live older eq
  obtain ⟨reg,cell⟩ := noTwinStores r noneFound clear
  refine ⟨?_,?_,cell,reg,r.last,r.position⟩
  · change Record t (args s f a n).dest _
    unfold Record
    rw [r.root.first,r.root.second,← eq]
    exact limbs _
  · rw [r.label,lowByte,eq]

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
