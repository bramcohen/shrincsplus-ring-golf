import SignMenuMiss2752
import SignPathSelectors

/-! Statement and proofs; built by the lead before landing.

The quarter children of a filled half record, read at the tip through the link slots at offset 48,
are the two quarter pointers stored by the menu for the half record: the child of side `b` is the
quarter record `b` of the owner slice at the nonce of the half, and it is a menu pointer of the
opening. -/
namespace Alias29.U2752.Signer.Scan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.WordMem
open Reveal.Opening (Row)
set_option autoImplicit false
set_option maxRecDepth 8500

open Signer.MenuMiss in
theorem quarter_word32 {o i : Nat} {x : Word} (c : Cell o i x) (t : MachineState) (b : Bool) :
    t.getWord32 (x + (if b then 4 else 0) + signExtend12 48) =
      extractWord32 (t.getMem (x + w 48)) (if b then 1 else 0) := by
  obtain ⟨ho, al, lo, hh, _⟩ := c
  unfold menu at lo hh
  have off : (signExtend12 (48 : BitVec 12)).toNat = 48 := by decide
  have a8 : (x + (if b then 4 else 0) + signExtend12 48).toNat =
      x.toNat + (if b then 4 else 0) + 48 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, off]
    cases b <;> simp <;> omega
  have base : (x + w 48).toNat = x.toNat + 48 := by
    rw [BitVec.toNat_add, w, BitVec.toNat_ofNat]
    omega
  have aligned : alignToDword (x + (if b then 4 else 0) + signExtend12 48) = x + w 48 := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, a8, base]
    cases b <;> simp <;> omega
  have idx : (x.toNat + (if b then 4 else 0) + 48) % 8 / 4 = (if b then 1 else 0) := by
    cases b
    · simp only [Bool.false_eq_true, if_false]
      omega
    · simp only [if_true]
      omega
  rw [getWord32_eq, aligned, byteOffset_eq, a8, idx]

open Signer.MenuMiss in
theorem quarter_child {o i k : Nat} {s t : MachineState} (ho : o < 64) (hi : i < 2) (hk : k < 25)
    (hn : ∀ j < 2, nonce s k j < 5) (f : Filled o i k s t) (b : Bool) :
    Row.quarter.child t (half o i k) b =
      quarter o i (if b then 1 else 0) (nonce s k (if b then 1 else 0)) := by
  have c := half_cell ho hi hk
  have l := f.links
  rw [Row.child]
  change (t.getWord32 (half o i k + (if b then 4 else 0) + signExtend12 48)).zeroExtend 64 = _
  rw [quarter_word32 c t b]
  cases b
  · change (extractWord32 (t.getMem (links o i k)) 0).zeroExtend 64 = _
    rw [l.1]
    exact (quarter_cell ho hi (by decide) (hn 0 (by decide))).load32
  · change (extractWord32 (t.getMem (links o i k)) 1).zeroExtend 64 = _
    rw [l.2]
    exact (quarter_cell ho hi (by decide) (hn 1 (by decide))).load32

open Signer.MenuMiss in
theorem quarter_inMenu {o i k : Nat} {s t : MachineState} (ho : o < 64) (hi : i < 2) (hk : k < 25)
    (hn : ∀ j < 2, nonce s k j < 5) (f : Filled o i k s t) (b : Bool) :
    PathWire.InMenu (Row.quarter.child t (half o i k) b) := by
  rw [quarter_child ho hi hk hn f b]
  have hb : (if b then 1 else 0) < 2 := by cases b <;> decide
  obtain ⟨_, al, lo, hh, _⟩ := quarter_cell ho hi hb (hn _ hb)
  unfold menu at lo hh
  unfold PathWire.InMenu
  omega

#print axioms quarter_word32
#print axioms quarter_child
#print axioms quarter_inMenu
end Alias29.U2752.Signer.Scan
