import SignLogCapMenuRebase2752
import SignLogCapChildLeaf2752
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
section
open ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.MenuMiss (degree header nonce table w row)
set_option maxHeartbeats 1500000

namespace MenuSame
variable {entry s t : MachineState} {o i k j : Nat}

theorem high (f : MenuSame entry s) (z : Word) (lo : 0x800000 ≤ z.toNat) :
    s.getMem z = entry.getMem z :=
  f z (by rintro rfl; exact absurd lo (by decide)) (.inr (.inr lo))

theorem source (f : MenuSame entry s) (z : Word) (hz : 0x44000 ≤ z.toNat ∧ z.toNat < 0x48000) :
    s.getMem z = entry.getMem z :=
  f z (by rintro rfl; exact absurd hz (by decide)) (.inr (.inl hz))

theorem degree_eq (f : MenuSame entry s) (j : Nat) : degree s j = degree entry j := by
  rw [degree,degree,f _ (by decide) (.inl (by decide))]

theorem header_eq (f : MenuSame entry s) : header s = header entry := by
  rw [header,header,f _ (by decide) (.inl (by decide))]

theorem nonce_eq (f : MenuSame entry s) (hk : k < 25) (hj : j < 2) :
    nonce s k j = nonce entry k j := by
  rw [nonce,MachineState.getByte,f.high]
  · rfl
  simp only [alignToDword_toNat,table,w,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem rows (f : MenuSame entry s) (ho : o < 64) (hi : i < 2) (hj : j < 2) :
    Signer.MenuChain.load s (row o i j) = Signer.MenuChain.load entry (row o i j) ∧
    Signer.MenuChain.load s (row o i j + 32) =
      Signer.MenuChain.load entry (row o i j + 32) := by
  have word (r : Word) (hr : r.toNat ≤ 48) :
      s.getMem (row o i j + r) = entry.getMem (row o i j + r) := by
    apply f.source
    simp only [row,w,BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  have zero : s.getMem (row o i j) = entry.getMem (row o i j) := by
    simpa using word 0 (by decide)
  unfold Signer.MenuChain.load
  constructor
  · rw [zero,word 8 (by decide),word 16 (by decide)]
  · rw [BitVec.add_assoc,BitVec.add_assoc,word 32 (by decide),word (32+8) (by decide),
      word (32+16) (by decide)]

end MenuSame

open Signer.Scan Signer.Scan.Stores Signer.OwnerMenu
variable {entry t : MachineState}

theorem MenuSame.choices (c : Choices entry) (fr : MenuSame entry t) : Choices t := by
  intro j d
  have span : 0x800000 ≤ (OwnerFinish.bank j d).toNat ∧
      (OwnerFinish.bank j d).toNat + 16 < 2^64 := by
    rw [OwnerFinish.bank,Reveal.atN,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have same : Reveal.lowerValue t (OwnerFinish.bank j d) =
      Reveal.lowerValue entry (OwnerFinish.bank j d) := by
    unfold Reveal.lowerValue
    rw [fr.high _ span.1,fr.high _ ?_,fr.high _ ?_]
    all_goals
      have h8 : (8 : Word).toNat = 8 := rfl
      have h16 : (16 : Word).toNat = 16 := rfl
      rw [BitVec.toNat_add_of_lt (by omega)]
      omega
  rw [same]
  exact c j d
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.MenuMiss (left right)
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
end
end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
