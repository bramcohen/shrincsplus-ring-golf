import SignLogCapMenuInputs2752

/-! See docs/reduction/SignLogCapMenuRebase2752.md. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.MenuMiss (nonce left right)
set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace MenuSame
variable {entry s t : MachineState} {q : Hash} {o b e k : Nat}

theorem quarter_eq (a : MenuSame entry s) (q : Hash) (ho : o < 64)
    (hb : b < 2) (he : e < 2) (hk : k < 25) :
    quarterValue q s o b e k = quarterValue q entry o b e k := by
  have row := a.rows ho hb he
  rw [quarterValue,quarterValue,a.header_eq,a.degree_eq,a.nonce_eq hk he,row.1,row.2]

theorem half_eq (a : MenuSame entry s) (q : Hash) (ho : o < 64)
    (hb : b < 2) (hk : k < 25) :
    halfValue q s o b k = halfValue q entry o b k := by
  rw [halfValue,halfValue,a.header_eq,a.degree_eq,a.quarter_eq q ho hb (by decide : 0 < 2) hk,
    a.quarter_eq q ho hb (by decide : 1 < 2) hk]

theorem value_eq (a : MenuSame entry s) (q : Hash) (key : Key) :
    key.value q s = key.value q entry := by
  cases key with
  | quarterKey o b e n =>
    have row := a.rows o.isLt b.isLt e.isLt
    rw [Key.value,Key.value,a.header_eq,a.degree_eq,row.1,row.2]
  | halfKey o b k => exact a.half_eq q o.isLt b.isLt k.isLt

theorem links (a : MenuSame entry s) {key : Key} (old : key.linked entry t) :
    key.linked s t := by
  cases key with
  | quarterKey => exact old
  | halfKey o b k =>
    refine ⟨?_,?_⟩
    · rw [Signer.MenuMiss.left,Signer.MenuMiss.right,a.nonce_eq k.isLt (by decide : 0 < 2),
        a.nonce_eq k.isLt (by decide : 1 < 2)]
      exact old.1
    · intro e
      rw [a.nonce_eq k.isLt e.isLt]
      exact old.2 e

theorem transport (a : MenuSame entry s) (ok : CacheOK q entry t) : CacheOK q s t := by
  intro key act live
  rw [Key.active,a 4376 (by decide) (.inl (by decide))] at act
  have old := ok key act live
  exact ⟨by rw [a.value_eq]; exact old.1,a.links old.2⟩

theorem cache_iff (a : MenuSame entry s) (q : Hash) (t : MachineState) :
    CacheOK q entry t ↔ CacheOK q s t := ⟨a.transport,a.symm.transport⟩

end MenuSame
end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
