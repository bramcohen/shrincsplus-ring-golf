import SignLogCapChildModRead2752

/-! See docs/reduction/SignLogCapChildInsert2752.md, "One recursive extension". -/
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel (divisor Fits)
open Alias29.U2752.LogHeads.Bucket.Site (ChildReady)
open Alias29.U2752.LogHeads.Bucket.Site.ChildInsert (mods Held joinHeader)
open Heap (rowModulus Placed)
open TopSeek (word)
set_option autoImplicit false
set_option maxHeartbeats 1600000

structure Static (h : Height) (s : MachineState) : Prop where
  modEq : ∀ j, 1 ≤ j → j < h.count → word s (framePtr j) 12 = divisor (rowModulus (moduli h) 1 j)
  member : ∀ j, 2 ≤ j → j < 2*h.count → parentMod h j ∈ mods h.value.toNat
  header : ∀ d j : Nat, d < h.value.toNat → 2^d ≤ j → j < 2*2^d →
    s.getMem (framePtr j+32) = joinHeader h.value.toNat d j

variable {j i m : Nat} {h : Height} {s t u : MachineState} {c : Nat → Nat}

theorem Ready.staticData (a : Ready h s t) (pc : s.pc = h.entry)
    (run : Steps SignerLog.image s (h.cost+390) (h.cost+390) t) : Static h t :=
  ⟨fun _ => a.modWord,fun _ => a.modMember,fun _ _ => Readback.headerAt pc run⟩

theorem Static.move (a : Static h s) (hi : j < 128)
    (keep : ∀ z : Word, 0x101000 ≤ z.toNat → z.toNat < 0x103000 →
      z ≠ framePtr j → z ≠ framePtr j+24 → t.getMem z = s.getMem z) : Static h t := by
  have eq (k : Nat) (hk : k < h.count) (off : Word) (ho : off.toNat = 8 ∨ off.toNat = 32) :
      t.getMem (framePtr k + off) = s.getMem (framePtr k + off) := by
    have size := (Heap.width h).2
    have dst := Lazy.frame_nat hi
    have src := Lazy.frame_nat (j := k) (by omega)
    have pos : (framePtr k+off).toNat = (framePtr k).toNat+off.toNat :=
      BitVec.toNat_add_of_lt (by omega)
    apply keep _ (by omega) (by omega)
    · intro e
      rw [e] at pos
      omega
    · intro e
      have extra : (24 : Word).toNat = 24 := rfl
      rw [e,BitVec.toNat_add_of_lt (by omega)] at pos
      omega
  refine ⟨?_,a.member,?_⟩
  · intro k lo bound
    rw [← a.modEq k lo bound,word,word,eq k bound _ (by decide)]
  · intro d k depth first last
    have bound : k < h.count := by
      have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show d+1 ≤ h.value.toNat by omega)
      rw [pow_succ] at le
      unfold Height.count
      omega
    exact (eq k bound _ (.inr rfl)).trans (a.header d k depth first last)

theorem Static.table (a : Static h s) (v : Placed (childLayout h) h s c)
    (lo : 2 ≤ j) (hi : j < h.count) (ptr : s.getReg .x4 = framePtr j)
    (room : c j < (childLayout h).cap j) :
    HT3.Matched.Table s (c j) (parentMod h j) := by
  obtain ⟨m,tab⟩ := v.toInventory.table lo hi ptr (v.room lo (by omega) room)
  have cell := v.cells j (by omega) (by omega)
  have parent : TopHash.parent s = framePtr (j/2) := by
    rw [TopHash.parent,ptr]
    exact cell.parent
  have eq := tab.modEq
  rw [TopHash.modulus,parent] at eq
  have modEq := a.modEq (j/2) (by omega) (by omega)
  have same := congrArg BitVec.toNat (modEq.symm.trans eq)
  have bound := tab.fit.2.1
  have small : parentMod h j < 2^32 := by
    have member := a.member j lo (by omega)
    generalize parentMod h j = n at *
    cases h <;> simp only [Height.value,show (4 : Word).toNat = 4 from rfl,
      show (5 : Word).toNat = 5 from rfl,show (6 : Word).toNat = 6 from rfl,
      mods,List.mem_cons,List.not_mem_nil,or_false] at member <;> omega
  unfold parentMod at small
  rw [divisor,divisor,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at same
  rw [parentMod,same]
  exact tab

theorem pairFromHeld {P : Word → Prop} (lo : 2 ≤ j) (hi : j < 128)
    (ptr : s.getReg .x4 = framePtr j) (root : s.getReg .x6 = 0x101040)
    (ready : ChildReady s) (left : Held P s i (s.getReg .x17))
    (right : Held P s i (s.getReg .x18)) : TopHash.PairReady s := by
  have span (p : Word) (e : OwnerOffer.Entry p) : TopHash.Span p 16 := by
    unfold OwnerOffer.Entry at e
    constructor <;> try unfold MEMORY_BYTES
    all_goals omega
  refine ⟨⟨ready.hash,ready.src,ready.len,ready.dst,ready.radix⟩,?_,?_,
    span _ left.1.basic.1,span _ right.1.basic.1⟩
  · rw [ptr,root]
    exact Lazy.frame_ne lo hi
  · rw [ptr]
    exact ⟨by rw [Lazy.frame_nat hi]; omega,(Lazy.frame_span hi).2,(Lazy.frame_span hi).1⟩

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows
