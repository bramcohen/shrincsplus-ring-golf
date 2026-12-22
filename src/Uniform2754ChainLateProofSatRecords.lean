import Uniform2754ChainLateProofSatStore
import Uniform2754ChainLateProofSatChannels

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Finset Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 2000000

/-- One group of rows stores a 32-bit key and a 288-bit proposed price per row. -/
structure Records where
  groups : ℕ
  count : ℕ → ℕ
  rows : ℕ → ℕ
  pools : ℕ
  address : ℕ → ℕ

def RowKey.code (r : RowKey) :=
  let w := r.w
  r.age * 2^27 + (if r.i then 2^25 else 0) + w.k * 2^20 + w.x * 2^15 +
    w.y * 2^10 + w.z * 32 + (w.tx + 3*w.ty + 9*w.tz)

def decodeKey (word : ℕ) : RowKey :=
  let t := word % 32
  ⟨decide (_root_.Uniform2754.DirectKernel.slice 1 25 word = 1), (word >>> 27) % 4,
    ⟨_root_.Uniform2754.DirectKernel.slice 5 4 word,_root_.Uniform2754.DirectKernel.slice 5 3 word,_root_.Uniform2754.DirectKernel.slice 5 2 word,_root_.Uniform2754.DirectKernel.slice 5 1 word,
      t%3,t/3%3,t/9⟩⟩

def Records.store (r : Records) : Store where
  groups := r.groups
  count := r.count
  key g j := decodeKey (_root_.Uniform2754.DirectKernel.slice 320 j (r.rows g))
  amount g j := _root_.Uniform2754.DirectKernel.slice 320 j (r.rows g) >>> 32
  locate k :=
    let pos := r.address k.code
    (pos >>> 8,pos % 256)
  pool i k := _root_.Uniform2754.DirectKernel.slice 288 ((if i then 32 else 0)+k) r.pools

theorem Records.small (r : Records) (n : ℕ) : (r.store.page n).Small := by
  constructor
  · intro i a w
    simp only [Store.page,Store.read]
    split
    · simp only [store,_root_.Uniform2754.DirectKernel.slice,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
      apply Nat.le_of_lt
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2^32),←pow_add]
      exact Nat.mod_lt _ (by decide : 0 < 2^320)
    exact Nat.zero_le _
  intro i k
  simp only [Store.page]
  split
  · simp only [store,_root_.Uniform2754.DirectKernel.slice,Nat.and_two_pow_sub_one_eq_mod]
    exact le_of_lt (Nat.mod_lt _ (by decide))
  exact Nat.zero_le _

#print axioms Records.small
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
