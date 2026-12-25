import SuffixBankData
import VerificationUnrank

/-! §3.4. Relate the split widths and the shared right table to the
four 112-bit verifier decoders, including the implicit final bucket. -/

namespace Alias29.U2752.SuffixBank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen (layer newV newNX)
open Uniform2752.Rank (words)
open Uniform2752.Rank.WordScan (W Wide build lookup runAt runSplit choose selected)
open Uniform2753.CountScreen (Digits)
set_option autoImplicit false

private theorem splitAt {m n k : Nat} (eq : m+n = k) (w : Digits k) (v : W) (z : Wide) :
    let w' : Digits (m+n) := fun i => w (Fin.cast eq i)
    List.ofFn (runAt eq w v z) = List.ofFn (runSplit w' v z) ∧
      (words w' v.toNat).card = (words w v.toNat).card := by
  subst k
  exact ⟨rfl, rfl⟩

def target (l : Fin 4) := BitVec.ofNat 64 (newV l.val)

theorem target_eq (l : Fin 4) : (target l).toNat = newV l.val := by
  have := (shape l).1
  exact bv_ofNat_toNat_of_lt (by omega)

/-- The cast to the two half lengths preserves the order of every
output digit and the cardinality used to check the incoming rank. -/
theorem decoder (l : Fin 4) (z : BitVec 112) :
    List.ofFn (Unrank.decode l (RankTests.scaled VerifyPlan.candidate l) z) =
      List.ofFn (runSplit (widths l) (target l) (z.setWidth 128)) ∧
    (words (widths l) (target l).toNat).card = newNX l.val := by
  have v : RankTests.scaled VerifyPlan.candidate l >>> 3 = target l := by
    apply BitVec.eq_of_toNat_eq
    rw [(Unrank.target l).1, target_eq]
  obtain ⟨digits, size⟩ := splitAt
    (show first l + second l = (layer l.val).plain + 9 by unfold first second; omega)
    (layer l.val).widths (target l) (z.setWidth 128)
  rw [Unrank.decode, Unrank.widths_eq, v]
  refine ⟨digits, size.trans ?_⟩
  rw [target_eq]
  exact (Uniform2752.CountScreen.counts l.isLt).1

/-- Read the right count selected by WordScan.choose. Every valid
rank gets a positive one-word divisor and a quotient that fits. -/
theorem Present.divisor {s : MachineState} {base : Nat} (h : Present s base tables)
    (l : Fin 4) (z : BitVec 112) (valid : z.toNat < newNX l.val) :
    let a := (build (Uniform2752.Rank.left (widths l))).table
    let b := (build (Uniform2752.Rank.right (widths l))).table
    let p := choose a b (target l) (z.setWidth 128)
    let index := target l - p.1
    let ptr := BitVec.ofNat 64 (addr base (slot l true 0) + 8*index.toNat)
    let v := s.getMem ptr
    accessValid ptr 8 = true ∧ v = lookup b index ∧ 0 < v.toNat ∧ v.toNat < 2^58 ∧
      p.2.toNat < v.toNat * 2^64 := by
  intro a b p index ptr v
  have small := (target_eq l).trans_lt (shape l).1
  have room : (z.setWidth 128).toNat < (words (widths l) (target l).toNat).card := by
    rw [(decoder l z).2, BitVec.toNat_setWidth_of_le (by decide)]
    exact valid
  obtain ⟨le, pos, top, residual⟩ :=
    selected (left l).fits (right l).fits (target l) (z.setWidth 128) small room
  have hi : index.toNat < 436 := by
    unfold index
    rw [BitVec.toNat_sub_of_le le]
    omega
  have row := h.atRef (right l)
  have read : v = lookup b index := (row.word _ hi).trans (dif_pos hi).symm
  refine ⟨row.valid _ hi, read, ?_⟩
  rw [read]
  exact ⟨pos, top, residual.trans_le (by
    rw [Nat.mul_comm _ (2^64)]
    exact Nat.mul_le_mul_right _ ((left l).fits.count _).le)⟩

#print axioms target_eq
#print axioms decoder
#print axioms Present.divisor
end Alias29.U2752.SuffixBank
