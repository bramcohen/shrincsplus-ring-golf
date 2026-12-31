import SignLogCapChildReserve2752
import SignLogCapPhysicalLists2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Which lists are being executed". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
set_option autoImplicit false

def payloadNat (a : BitVec 256) : Nat :=
  a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120

theorem payload_bound (a : BitVec 256) : payloadNat a < 131 * 2^120 := by
  unfold payloadNat
  omega

def decoded (a : BitVec 256) : RowLabel :=
  ⟨payloadNat a, Nat.lt_trans (payload_bound a) (by decide)⟩

theorem decoded_low (a : BitVec 256) :
    (decoded a).val % 2^64 = a.toNat % 2^64 := by
  change payloadNat a % 2^64 = _
  unfold payloadNat
  omega

theorem modulus_dvd {H m : Nat} (height : H = 4 ∨ H = 5 ∨ H = 6) (hm : m ∈ mods H) :
    m ∣ 2^64 := by
  have allowed : m = 128 ∨ m = 512 ∨ m = 16 ∨ m = 256 := by
    rcases height with rfl | rfl | rfl <;> simp [mods] at hm <;> omega
  rcases allowed with rfl | rfl | rfl | rfl <;> decide

theorem tag_low {H m : Nat} (height : H = 4 ∨ H = 5 ∨ H = 6) (hm : m ∈ mods H)
    (a : BitVec 256) : (decoded a).val % m = a.toNat % 2^64 % m := by
  rw [← decoded_low, Nat.mod_mod_of_dvd _ (modulus_dvd height hm)]

theorem owner_tag (a : BitVec 256) :
    (rowTag 0 (decoded a)).val = a.toNat % 2^64 % 128 := by
  change (decoded a).val % 2^120 % 128 = _
  rw [Nat.mod_mod_of_dvd _ (by decide : 128 ∣ 2^120)]
  exact tag_low (H := 4) (Or.inl rfl) (by decide) a

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
