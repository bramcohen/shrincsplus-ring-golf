import SignLogCapChildChains2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "Storage and the tip case". -/
namespace Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.MenuChain (Triple load Done)
open Signer.MenuMiss (quarter half menu)
set_option autoImplicit false

def CacheSlot (p : Word) :=
  0x80000 ≤ p.toNat ∧ p.toNat + 64 ≤ 0x100000 ∧ p.toNat % 64 = 0

theorem half_slot {o b k : Nat} (ho : o < 64) (hb : b < 2) (hk : k < 25) :
    CacheSlot (half o b k) := by
  simp only [CacheSlot,half,Signer.MenuMiss.w,menu,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : _ < 2^64)]
  omega

theorem quarter_slot {o b e n : Nat} (ho : o < 64) (hb : b < 2) (he : e < 2) (hn : n < 5) :
    CacheSlot (quarter o b e n) := by
  simp only [CacheSlot,quarter,Signer.MenuMiss.w,menu,BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega : _ < 2^64)]
  omega

def Certified (s : MachineState) (p : Word) (pair : Triple × Triple) (links : Word) :=
  load s p = pair.1 ∧ load s (p+24) = pair.2 ∧ s.getMem (p+48) = links

def Retained (s t : MachineState) :=
  ∀ p : Word, CacheSlot p → s.getMem (p+56) ≠ 0 →
    ∀ i : Word, i.toNat < 64 → t.getMem (p+i) = s.getMem (p+i)

variable {s t : MachineState} {p dest hdr links : Word} {pair : Triple × Triple}

theorem retained_cold (done : Done s t hdr dest pair) (slot : CacheSlot dest)
    (cold : s.getMem (dest+56) = 0) : Retained s t := by
  intro x hx live i hi
  have ne : x.toNat ≠ dest.toNat := by
    intro e
    rw [BitVec.eq_of_toNat_eq e] at live
    exact live cold
  unfold CacheSlot at hx slot
  apply done.frame
  · right
    rw [BitVec.toNat_add]
    omega
  · rw [BitVec.toNat_add]
    omega

theorem certified_cold (done : Done s t hdr dest pair)
    (initial : s.getMem (dest+48) = links) : Certified t dest pair links :=
  ⟨done.root,done.mark,done.links.trans initial⟩

theorem Certified.keep (cert : Certified s p pair links) (keep : Retained s t)
    (slot : CacheSlot p) (live : s.getMem (p+56) ≠ 0) : Certified t p pair links := by
  have h := keep p slot live
  refine ⟨?_,?_,(h 48 (by decide)).trans cert.2.2⟩
  · refine Eq.trans ?_ cert.1
    unfold load
    have same : t.getMem p = s.getMem p := by simpa using h 0 (by decide)
    rw [same,h 8 (by decide),h 16 (by decide)]
  · refine Eq.trans ?_ cert.2.1
    unfold load
    rw [BitVec.add_assoc,BitVec.add_assoc,h 24 (by decide),h (24+8) (by decide),
      h (24+16) (by decide)]

end Alias29.U2752.LogHeads.Bucket.Site.ChildInsert
