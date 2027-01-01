import SignLogCapMenuKey2752
import Alias29Rv
import SignLogCapMenuFrozen2752

/-! The cache certificate reads its entry state only through the header
word 4320, the depth word 4376, the degree word 5120, the menu rows from
0x44000 and the nonce table from 0xffb400. So it moves to any entry that
agrees with the old one off the refusal counter 0x18f8. The owner walk
uses this to keep its entry equal to the start state with the current
counter (the callback changes only that word of the frozen bands).

Hypotheses: none. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.MenuChain (Triple load)
open Signer.MenuMiss (quarter half menu row serial degree header nonce table)
set_option autoImplicit false

/-- Two entry states agree off the refusal counter. -/
def Agree (e e' : MachineState) := ∀ z : Word, z ≠ 0x18f8 → e'.getMem z = e.getMem z

/-- The start state with the current refusal counter. -/
def entryAt (t₀ u : MachineState) : MachineState := t₀.setMem 0x18f8 (u.getMem 0x18f8)

variable {e e' t₀ u t s : MachineState} {q : Hash}

theorem entryAt_agree (t₀ u : MachineState) : Agree t₀ (entryAt t₀ u) := by
  intro z hz
  unfold entryAt MachineState.setMem MachineState.getMem
  simp only [beq_iff_eq, hz, if_false]

theorem entryAt_pad (t₀ u : MachineState) : (entryAt t₀ u).getMem 0x18f8 = u.getMem 0x18f8 := by
  unfold entryAt MachineState.setMem
  simp only [MachineState.getMem, beq_self_eq_true, if_true]

theorem entryAt_congr (same : t.getMem 0x18f8 = u.getMem 0x18f8) : entryAt t₀ t = entryAt t₀ u := by
  unfold entryAt
  rw [same]

theorem Agree.symm (a : Agree e e') : Agree e' e := fun z hz => (a z hz).symm

theorem Agree.trans {e'' : MachineState} (a : Agree e e') (b : Agree e' e'') : Agree e e'' :=
  fun z hz => (b z hz).trans (a z hz)

theorem entryAt_agree2 (t₀ t u : MachineState) : Agree (entryAt t₀ u) (entryAt t₀ t) :=
  (entryAt_agree t₀ u).symm.trans (entryAt_agree t₀ t)

theorem Agree.word (a : Agree e e') {z : Word} (h : z.toNat ≠ 0x18f8) : e'.getMem z = e.getMem z :=
  a z (fun eq => h (by rw [eq]; rfl))

theorem Agree.header (a : Agree e e') : Signer.MenuMiss.header e' = Signer.MenuMiss.header e := by
  unfold Signer.MenuMiss.header
  rw [a.word (by decide)]

theorem Agree.degree (a : Agree e e') (j : Nat) : Signer.MenuMiss.degree e' j = Signer.MenuMiss.degree e j := by
  unfold Signer.MenuMiss.degree
  rw [a.word (by decide)]

theorem Agree.depth (a : Agree e e') : e'.getMem 4376 = e.getMem 4376 := a.word (by decide)

theorem Agree.load (a : Agree e e') (p : Word) (lo : 0x1900 ≤ p.toNat) (hi : p.toNat < 2^40) :
    Signer.MenuChain.load e' p = Signer.MenuChain.load e p := by
  have o8 : (8 : Word).toNat = 8 := rfl
  have o16 : (16 : Word).toNat = 16 := rfl
  have h8 : (p+8).toNat = p.toNat + 8 := by rw [BitVec.toNat_add_of_lt (by omega),o8]
  have h16 : (p+16).toNat = p.toNat + 16 := by rw [BitVec.toNat_add_of_lt (by omega),o16]
  unfold Signer.MenuChain.load
  rw [a.word (by omega),a.word (by rw [h8]; omega),a.word (by rw [h16]; omega)]

theorem row_nat {o b j : Nat} (ho : o < 64) (hb : b < 2) (hj : j < 2) :
    (row o b j).toNat = 0x44000 + 64*(4*o+2*b+j) := by
  unfold row Signer.MenuMiss.w
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem Agree.rows (a : Agree e e') {o b j : Nat} (ho : o < 64) (hb : b < 2) (hj : j < 2) :
    Signer.MenuChain.load e' (row o b j) = Signer.MenuChain.load e (row o b j) ∧
      Signer.MenuChain.load e' (row o b j + 32) = Signer.MenuChain.load e (row o b j + 32) := by
  have r := row_nat ho hb hj
  have o32 : (32 : Word).toNat = 32 := rfl
  have r32 : (row o b j + 32).toNat = 0x44000 + 64*(4*o+2*b+j) + 32 := by
    rw [BitVec.toNat_add_of_lt (by omega),o32,r]
  exact ⟨a.load _ (by omega) (by omega),a.load _ (by omega) (by omega)⟩

theorem Agree.nonce (a : Agree e e') {k j : Nat} (hk : k < 25) (hj : j < 2) :
    Signer.MenuMiss.nonce e' k j = Signer.MenuMiss.nonce e k j := by
  unfold Signer.MenuMiss.nonce MachineState.getByte
  have at_ : (table k + Signer.MenuMiss.w j).toNat = 0xffb400 + 2*k + j := by
    unfold table Signer.MenuMiss.w
    rw [BitVec.toNat_add_of_lt] <;> rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  rw [a.word (by rw [alignToDword_toNat,at_]; omega)]

theorem Agree.value (a : Agree e e') (key : Key) : key.value q e' = key.value q e := by
  cases key with
  | quarterKey o b j n =>
    obtain ⟨r0,r1⟩ := a.rows o.isLt b.isLt j.isLt
    simp only [Key.value]
    rw [a.header,a.degree,r0,r1]
  | halfKey o b k =>
    obtain ⟨r0,r1⟩ := a.rows o.isLt b.isLt (show 0 < 2 by decide)
    obtain ⟨s0,s1⟩ := a.rows o.isLt b.isLt (show 1 < 2 by decide)
    simp only [Key.value,halfValue,quarterValue]
    rw [a.header,a.degree,a.degree,r0,r1,s0,s1,a.nonce k.isLt (show 0 < 2 by decide),
      a.nonce k.isLt (show 1 < 2 by decide)]

theorem Agree.linked (a : Agree e e') (key : Key) (h : key.linked e s) : key.linked e' s := by
  cases key with
  | quarterKey o b j n => exact h
  | halfKey o b k =>
    simp only [Key.linked,Signer.MenuMiss.left,Signer.MenuMiss.right] at h ⊢
    rw [a.nonce k.isLt (show 0 < 2 by decide),a.nonce k.isLt (show 1 < 2 by decide)]
    refine ⟨h.1,fun j => ?_⟩
    rw [a.nonce k.isLt j.isLt]
    exact h.2 j

theorem Agree.active (a : Agree e e') (key : Key) (h : key.active e') : key.active e := by
  unfold Key.active at h ⊢
  rw [← a.depth]
  exact h

/-- The cache moves to an entry that agrees off the refusal counter. -/
theorem CacheOK.reentry (ok : CacheOK q e s) (a : Agree e e') : CacheOK q e' s := by
  intro key act live
  obtain ⟨cert,link⟩ := ok key (a.active key act) live
  refine ⟨?_,a.linked key link⟩
  rw [a.value key]
  exact cert

/-- The frozen bands move to an entry that agrees off the refusal counter,
given the counter itself. -/
theorem Frozen.reentry (fr : Frozen e s) (a : Agree e e')
    (pad : s.getMem 0x18f8 = e'.getMem 0x18f8) : Frozen e' s := by
  intro z hz
  by_cases eq : z = 0x18f8
  · rw [eq]
    exact pad
  · rw [a z eq]
    exact fr z hz

#print axioms entryAt_agree
#print axioms entryAt_pad
#print axioms entryAt_congr
#print axioms CacheOK.reentry
#print axioms Frozen.reentry
end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
