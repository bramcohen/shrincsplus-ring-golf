import SignLogCapSeekScan2752
import SignLogCapSeekSuspendMove2752

/-! Scan exhaustion at a nonroot frame (docs/reduction/SignLogSeekInvariant2752.md,
"Suspension on finite arrays"): a scan that skips to the end of the opposite batch, then
the advance at index 51 (TopSeek.incWord, STEP+1 and CUR 0 in the frame's state word),
gives `waiting` at t+1. The advance writes one doubleword below the slot region, so the
emitted pairs and their links are unchanged. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Stores.OwnerOffer (Tree)
set_option autoImplicit false

variable {l : Tree} {s u : M} {n : Counts} {i t r : ℕ}

theorem fr_toNat (i c : ℕ) (hi : i < 128) (hc : c < 64) :
    (fr i + BitVec.ofNat 64 c).toNat = 0x101000+64*i+c := by
  unfold fr w
  rw [BitVec.toNat_add,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : 0x101000+64*i < 2^64),Nat.mod_eq_of_lt (by omega : c < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem fr_state (i : ℕ) (hi : i < 128) :
    alignToDword (fr i + 24) = fr i + 24 ∧ byteOffset (fr i + 24) / 4 = 0 ∧
    alignToDword (fr i + 28) = fr i + 24 ∧ byteOffset (fr i + 28) / 4 = 1 := by
  have e24 : (alignToDword (fr i + 24)).toNat = 0x101000+64*i+24-24%8 :=
    frame_align i 24 hi (by decide)
  have e28 : (alignToDword (fr i + 28)).toNat = 0x101000+64*i+28-28%8 :=
    frame_align i 28 hi (by decide)
  have n24 : (fr i + 24).toNat = 0x101000+64*i+24 := fr_toNat i 24 hi (by decide)
  have n28 : (fr i + 28).toNat = 0x101000+64*i+28 := fr_toNat i 28 hi (by decide)
  refine ⟨BitVec.eq_of_toNat_eq ?_,?_,BitVec.eq_of_toNat_eq ?_,?_⟩
  · rw [e24,n24]; omega
  · rw [byteOffset_eq,n24]; omega
  · rw [e28,n24]; omega
  · rw [byteOffset_eq,n28]; omega

/-- The advance leaves STEP = t+1 and CUR = 0. -/
theorem advance_word (hi : i < 128) (x4 : s.getReg .x4 = fr i)
    (wr : TopSeek.Write s u (TopSeek.incWord s)) (x13 : s.getReg .x13 = w t)
    (lt : t+1 < 2^32) : rd u (fr i+24) = w (t+1) ∧ rd u (fr i+28) = 0 := by
  obtain ⟨a24,b24,a28,b28⟩ := fr_state i hi
  have st : u.getMem (fr i + 24) = TopSeek.incWord s := by
    have := wr.stored
    unfold TopSeek.stateAddr at this
    rwa [x4] at this
  have ex := WordMem.extractWord32_replaceWord32_same
  have ot := WordMem.extractWord32_replaceWord32_other
  unfold rd Append.pointer
  rw [WordMem.getWord32_eq,WordMem.getWord32_eq,a24,b24,a28,b28,st]
  unfold TopSeek.incWord
  rw [(ot _ _).2,(ex _ _).1,(ex _ _).2,x13]
  constructor
  · apply BitVec.eq_of_toNat_eq
    have o1 : (1 : Word).toNat = 1 := rfl
    simp only [BitVec.toNat_setWidth,BitVec.truncate_eq_setWidth,BitVec.toNat_add,
      BitVec.toNat_ofNat,w,o1]
    omega
  · rfl

/-- A hit saves CUR = the next opposite slot and keeps STEP. -/
theorem found_word (hi : i < 128) (x4 : s.getReg .x4 = fr i) {c : Word}
    (wr : TopSeek.Write s u (replaceWord32 (s.getMem (TopSeek.stateAddr s)) 1 (c.truncate 32)))
    (small : c.toNat < 2^32) :
    rd u (fr i+24) = rd s (fr i+24) ∧ rd u (fr i+28) = c := by
  obtain ⟨a24,b24,a28,b28⟩ := fr_state i hi
  have st : u.getMem (fr i + 24) =
      replaceWord32 (s.getMem (fr i + 24)) 1 (c.truncate 32) := by
    have := wr.stored
    unfold TopSeek.stateAddr at this
    rwa [x4] at this
  have ex := WordMem.extractWord32_replaceWord32_same
  have ot := WordMem.extractWord32_replaceWord32_other
  unfold rd Append.pointer
  simp only [WordMem.getWord32_eq,a24,b24,a28,b28]
  rw [st]
  refine ⟨by rw [(ot _ _).2],?_⟩
  rw [(ex _ _).2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.truncate_eq_setWidth]
  omega

/-- Memory below the slot region changes only at the frame's state word. -/
theorem write_slots (x4 : s.getReg .x4 = fr i) (hi : i < 128) {v : Word}
    (wr : TopSeek.Write s u v) :
    ∀ q : Word, 0x104000 ≤ q.toNat → u.getMem q = s.getMem q := by
  intro q hq
  apply wr.keep
  intro e
  have : (TopSeek.stateAddr s).toNat < 0x104000 := by
    unfold TopSeek.stateAddr
    rw [x4]
    have h24 : (fr i + 24).toNat = 0x101000+64*i+24 := fr_toNat i 24 hi (by decide)
    omega
  rw [e] at hq
  omega

/-- Exhaustion gives waiting at t+1. -/
theorem exhaust_waiting (top : i < 2^height l) (h128 : i < 128)
    (sc : scanning l s n i t r)
    (full : matchesAt l s n i t (widthAt t))
    (x4 : s.getReg .x4 = fr i) (x13 : s.getReg .x13 = w t) (lt : t+1 < 2^32)
    (ci : n i ≤ cap l i) (cl : n (2*i) ≤ cap l (2*i)) (cr : n (2*i+1) ≤ cap l (2*i+1))
    (wr : TopSeek.Write s u (TopSeek.incWord s)) :
    waiting l u n i (t+1) := by
  obtain ⟨sz,_,_,_,_,_,_⟩ := sc
  have keep := write_slots x4 h128 wr
  obtain ⟨sl,sr⟩ := sz
  have left : (t+2)/2 ≤ cap l (2*i) := by omega
  have right : (t+1)/2 ≤ cap l (2*i+1) := by omega
  have same : emitted l u i t (widthAt t) = emitted l s i t (widthAt t) :=
    emitted_keep keep top left right le_rfl
  obtain ⟨st,cu⟩ := advance_word h128 x4 wr x13 lt
  refine ⟨⟨sl,sr⟩,?_,st,cu⟩
  obtain ⟨len,links⟩ := full
  have hi : i < 2^(height l+1) := by rw [Nat.pow_succ]; omega
  refine ⟨?_,fun j ab e => ?_⟩
  · show (emitted l u i (t+1) 0).length = n i
    rw [← emitted_width,same]
    exact len
  · change (emitted l u i (t+1) 0)[j]? = some ab at e
    rw [← emitted_width,same] at e
    have jl : j < n i := by
      have := (List.getElem?_eq_some_iff.mp e).1
      rw [len] at this
      exact this
    exact (linked_keep keep hi (by omega) ab).mpr (links j ab e)

#print axioms fr_state
#print axioms advance_word
#print axioms found_word
#print axioms write_slots
#print axioms exhaust_waiting
end Alias29.U2752.LogHeads.Bucket.Site.S11
