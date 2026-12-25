import Alias29HtsPrice
/- Adapted from the 2756 upper tree loop to the Alias29 signing image. -/
namespace Alias29.Images.FieldTree.Hts
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Startup
open ShrincsGolfCandidate.S2795.Scheme ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside Ret)
open Alias29.Images.Tree (coefBufA coefBufB htN htHeight htDeep shallow leafIdx below_sp shl_ofNat rv64_remu_ofNat leafPos_spec)
open Alias29.Images.FieldTree.Pre (ADDR_AUTH0)
set_option maxRecDepth 6400
set_option maxHeartbeats 325000
set_option linter.unusedSimpArgs false
open Sr
open Alias29.Images.FieldTree.Pre (htCarryT ADDR_UB ubA)
structure HTPos where
  lf0 : Fin (htN 0)
  lf1 : Fin (htN 1)
  lf2 : Fin (htN 2)
  lf3 : Fin (htN 3)
  deriving DecidableEq
def HTPos.leafAt (p : HTPos) : Nat → Nat | 0 => p.lf0.val | 1 => p.lf1.val | 2 => p.lf2.val | _ => p.lf3.val
def HTPos.nat (p : HTPos) : Nat := p.lf0.val + p.lf1.val * 2 ^ 9 + p.lf2.val * 2 ^ 19 + p.lf3.val * 2 ^ 28
def htTree (l pos : Nat) : Nat := pos / 2 ^ (htBitOffset l + htHeight l)
def HTPos.sh (p : HTPos) : Nat := shallow 1 p.lf1.val + shallow 3 p.lf3.val
/-- log2 of the number of round-0 owners, and that number: 16, 32 or 64. -/
def HTPos.uLog (p : HTPos) : Nat := 4 + p.sh
def HTPos.U (p : HTPos) : Nat := 2 ^ p.uLog

structure GoodDigest where
  pos : HTPos
def pathLen (l lf : Nat) : Nat := htHeight l - shallow l lf
def layLen (p : HTPos) (l : Nat) : Nat := pathLen l (p.leafAt l) - 1 - (if l = 3 then 1 else 0)
def laySlot (p : HTPos) : Nat → Nat
  | 0 => p.uLog
  | l + 1 => laySlot p l + layLen p l
abbrev nP (p : HTPos) (l : Nat) : Nat := pathLen l (p.leafAt l) - 1
abbrev pEnd (p : HTPos) (l : Nat) : Nat := laySlot p l + nP p l

theorem pos_nums (p : HTPos) {l : Nat} (hl : l < 4) : p.leafAt l < htN l ∧ shallow l (p.leafAt l) ≤ 1 ∧ 4 ≤ p.uLog ∧ p.uLog ≤ laySlot p l ∧ pEnd p l ≤ 37 ∧
    7 ≤ nP p l ∧ nP p l ≤ 9 ∧ (l < 3 → laySlot p (l + 1) = pEnd p l) ∧ (l = 3 → pEnd p l = 37) ∧ nP p l + 1 = htHeight l - shallow l (p.leafAt l) := by
  obtain ⟨⟨a0, h0⟩, ⟨a1, h1⟩, ⟨a2, h2⟩, ⟨a3, h3⟩⟩ := p
  simp only [htN] at h0 h1 h2 h3
  have n0 : ¬ 512 ≤ a0 := by omega
  have n2 : ¬ 512 ≤ a2 := by omega
  by_cases c1 : 960 ≤ a1 <;> by_cases c3 : 312 ≤ a3 <;> interval_cases l <;>
    simp [pEnd, nP, laySlot, layLen, pathLen, HTPos.uLog, HTPos.sh, HTPos.leafAt, shallow, htHeight, htDeep, htN, n0, n2, c1, c3, h0, h1, h2, h3]

theorem off_nums {l : Nat} (hl : l < 4) : 0x25e0 ≤ slotA (1 + htChainOff l) ∧ slotA (1 + htChainOff (l + 1)) = slotA (1 + htChainOff l) + 32 * htL l ∧
    slotA (1 + htChainOff (l + 1)) ≤ 0x30a0 := by
  interval_cases l <;> decide


def ofAccepted (x : Digest.Accepted) : HTPos :=
  let p := Fields.coord x
  ⟨p.1,p.2.1,p.2.2.1,p.2.2.2⟩
theorem coord_eq (x : Digest.Accepted) : (ofAccepted x).nat = Alias29.Images.FieldTree.Pre.position x := rfl
theorem treeIds (p : HTPos) : htTree 0 p.nat = p.nat / 512 ∧ htTree 1 p.nat = p.nat / 524288 ∧
    htTree 2 p.nat = p.nat / 268435456 ∧ htTree 3 p.nat = 0 := by
  have h0 : p.lf0.val < 512 := p.lf0.isLt
  have h1 : p.lf1.val < 992 := p.lf1.isLt
  have h2 : p.lf2.val < 512 := p.lf2.isLt
  have h3 : p.lf3.val < 412 := p.lf3.isLt
  refine ⟨rfl,rfl,rfl,Nat.div_eq_of_lt ?_⟩
  change p.nat < 137438953472
  unfold HTPos.nat;omega

#print axioms treeIds
end Alias29.Images.FieldTree.Hts
