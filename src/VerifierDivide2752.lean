import VerifierDivideFirst
import VerifierRing2752
import Wire2752Sig

/-! The image on loader inputs up to the first low-strip extraction.
Only the existing digest gate is assumed to have accepted. -/
namespace Alias29.U2752.Verifier.FirstDivide
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.Digest (Accepted good)
open Alias29.Images.Fields (Outside)
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 25000

/-- For an encoded signature the high digit belongs to the guard.
The salt has high radix one, so it consumes no high-strip bits. -/
private theorem guard_digit {k : Fin 4} (sig : Wire.Sig2752 k) :
    (Wire.pack sig).toNat / 256^2549 % 135 = sig.guard.val / 2^121 := by
  obtain ⟨packed, low, _⟩ := Wire.pack_toNat sig
  have small : sig.guard.val / 2^121 < 135 := by
    apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
    exact sig.guard.isLt.trans_eq (Nat.mul_comm _ _)
  rw [packed, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt low, Nat.zero_add]
  unfold Wire.layout Wire.fields
  rw [Wire.Split.refPack, Wire.Split.refPack]
  simp only [Nat.div_eq_of_lt sig.salt.isLt, Nat.zero_add, Nat.one_mul,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt small]

theorem AtExtract.guard {s u t : MachineState} {input : ShrincsGolf.Input size .verify}
    (out : AtExtract s u t input) {k : Fin 4} (sig : Wire.Sig2752 k)
    (packed : input.2.2 = Wire.pack sig) :
    (t.getReg .x17).toNat = sig.guard.val / 2^121 := by
  rw [out.digit, dividend, packed]
  exact guard_digit sig

/-- The data frame from the loader discharges all four descriptor
reads. No input layout, descriptor or machine-state hypotheses remain. -/
theorem fromInput (kg sg : Image) (input : ShrincsGolf.Input size .verify) (h : Hash)
    (g : good (Locate.answer h input)) :
    let a : Accepted := ⟨Locate.answer h input, g⟩
    let z := initialState (submission kg sg image) .verify input
    let k := Locate.count (Locate.indexOf a.val)
    let q := dividend input / 135
    ∃ s t u w, RingDigits.AtUnpack s t a ∧ AtExtract t u w input ∧
      RankFront.Loaded w ∧
      (∀ p : Word, base ≤ p.toNat → w.getMem p = z.getMem p) ∧
      ∀ fuel, evalWithAnswerFn h
        (Riscv.execute image (fuel + (1380 + k + instructions 50 q)) z) =
        (evalWithAnswerFn h (Riscv.execute image fuel w)).charge (1668 + k + cycles 50 q) 1 := by
  obtain ⟨s, t, _, frame, entry, live, bank, start⟩ := RingDigits.fromInput kg sg input h g
  let z := initialState (submission kg sg image) .verify input
  have data : ∀ p : Word, base ≤ p.toNat → t.getMem p = z.getMem p := by
    intro p high
    unfold base at high
    exact (entry.keep p (by unfold Outside; omega)).trans
      (frame.mem p (by omega) (by intro e; subst p; revert high; decide)
        (by intro e; subst p; revert high; decide))
  have desc : Descriptor t := (initial kg sg input).keep
    (fun p lo _ => data p (Nat.le_trans (by decide : base ≤ descriptors) lo))
  obtain ⟨u, w, result, finish⟩ := execute input entry.address live desc
  refine ⟨s, t, u, w, entry, result, bank.keep ?_, ?_, ?_⟩
  · intro p lo _
    unfold RankFront.start at lo
    exact result.frame p (by omega)
  · intro p hi
    exact (result.frame p (by unfold base at hi; omega)).trans (data p hi)
  · intro fuel
    let k := Locate.count (Locate.indexOf (Locate.answer h input))
    let q := dividend input / 135
    have eq := start (fuel + (1030 + instructions 50 q))
    rw [finish h fuel, charge_charge] at eq
    rw [show fuel + (1030 + instructions 50 q) + (350 + k) =
        fuel + (1380 + k + instructions 50 q) by omega,
      show 638 + k + (1030 + cycles 50 q) = 1668 + k + cycles 50 q by omega] at eq
    exact eq

end Alias29.U2752.Verifier.FirstDivide
