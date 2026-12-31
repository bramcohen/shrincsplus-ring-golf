import Alias29TreeField
import Alias29TreeLeafModel
import Alias29SrSpec
import Alias29JointCarry
/- Adapted from 2756 Match search routines and S2795 word helpers. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp Startup
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pre (htCarryT)
abbrev TAG_H_WOTS : Nat := 4
abbrev START_MAX : Nat := 2
abbrev K_HIT_144 : Nat := 128070
def N_HTX : Nat → Nat | 0 => 3200990800998976256042389329134010 | 1 => 3133848225165727269093951078903182 | 2 => 3200990800998976256042389329134010 | _ => 3133848225165727269093951078903182
def htBarrettM (l : Nat) := 2 ^ 175 / N_HTX l
def htLeft (l : Nat) := (htL l + 1) / 2
def htRight (l : Nat) := htL l / 2
def roWords : List Word := [9, 512, 0, 21, 54, 435, 54398, 722181, 6966751860, 4661196763697758650, 173526059027460, 14961144417257681211, 163840, 512, 9696, 1, 10, 992, 9, 22, 43, 396, 55563, 898520, 7115953410, 3480841242460269966, 169886252698226, 15281686352097167908, 65536, 960, 10368, 1, 9, 512, 19, 21, 54, 435, 54398, 1064219, 6966751860, 4661196763697758650, 173526059027460, 14961144417257681211, 163840, 512, 11072, 1, 9, 412, 28, 22, 43, 396, 55563, 1328199, 7115953410, 3480841242460269966, 169886252698226, 15281686352097167908, 65536, 312, 11744, 1]
def MetaAt (s : MachineState) (m : Word) (l : Nat) : Prop := ∀ i < 16, s.getMem (m + BitVec.ofNat 64 (8 * i)) = roWords.getD (16 * l + i) 0
def WDigs (s : MachineState) (ds : List Nat) (n : Nat) : Prop := ∀ c < n, s.getMem (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * c)) = BitVec.ofNat 64 (ds.getD c 0)
def wireHWots (layer tree leaf ctrL : Nat) (left right : Node) : Query :=
  mkQuery 1 (by decide) fun w =>
    if w = 0 then BitVec.ofNat 64 (
      TAG_H_WOTS +
      (layer % 16) * 2 ^ 8 +
      (leaf % 4096) * 2 ^ 12 +
      (ctrL % 2 ^ 24) * 2 ^ 24 +
      nodeHiBit left * 2 ^ 48 +
      nodeHiBit right * 2 ^ 49)
    else if w = 1 then BitVec.ofNat 64 tree
    else if w = 2 then nodeLo0 left
    else if w = 3 then nodeLo1 left
    else if w = 4 then nodeLo0 right
    else if w = 5 then nodeLo1 right
    else 0
def digFind (w k s : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, d, r => (d, r)
  | fuel + 1, d, r =>
    let c := if d ≤ s then cntW w k (s - d) else 0
    if r < c then (d, r) else digFind w k s fuel (d + 1) (r - c)

def unrankHalf (w : Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | k + 1, s, r => let x := digFind w k s w 0 r; x.1 :: unrankHalf w k (s - x.1) x.2

/-- Sum of the left half at or after `s0` of word number `r`, and the rank that is left. -/
def splitFind (w h g V : Nat) : Nat → Nat → Nat → Nat × Nat
  | 0, s0, r => (s0, r)
  | fuel + 1, s0, r =>
    let c := cntW w h s0 * cntW w g (V - s0)
    if r < c then (s0, r) else splitFind w h g V fuel (s0 + 1) (r - c)

def unrankWots (l r : Nat) : List Nat :=
  let x := splitFind (htW l) (htLeft l) (htRight l) (htV l) (htV l) 0 r
  let R := cntW (htW l) (htRight l) (htV l - x.1)
  unrankHalf (htW l) (htLeft l) x.1 (x.2 / R) ++ unrankHalf (htW l) (htRight l) (htV l - x.1) (x.2 % R)
def WotsOK (l : Nat) (v : List Nat) : Prop := v.length = htL l ∧ (∀ d ∈ v, d < htW l) ∧ v.sum = htV l
def startsOf (l : Nat) (v : List Nat) : Nat := v.count (htW l - 1)

namespace Fold
/-- Ordinary chains: `c < foldA l` (18 or 19). Absorbing chains: last 3 chains (`foldA l ≤ c < htL l`). -/
def foldA (l : Nat) : Nat := htL l - 3
/-- Number of folded pairs: 9 or 10. -/
def foldM (l : Nat) : Nat := (foldA l + 1) / 2
/-- **The rule of the cyclic 3-chain folded leaf** (staggered offsets 0, 3, 6 mod `foldM l` ∈ {9, 10}):
    the three circular arcs `[0, d0)`, `[3, 3+d1)`, `[6, 6+d2)` cover `0 .. foldM l - 1`. -/
def FoldOK (l : Nat) (ds : List Nat) : Prop :=
  let a := foldA l; let m := foldM l
  let d0 := ds.getD a 0; let d1 := ds.getD (a + 1) 0; let d2 := ds.getD (a + 2) 0
  (3 ≤ d0 ∨ m - 3 ≤ d2 ∨ m ≤ d1) ∧
  (3 ≤ d1 ∨ 6 ≤ d0 ∨ m ≤ d2) ∧
  (m - 6 ≤ d2 ∨ m - 3 ≤ d1 ∨ m ≤ d0)
instance (l : Nat) (ds : List Nat) : Decidable (FoldOK l ds) := by unfold FoldOK; infer_instance
end Fold

def skipOK (l : Nat) (v : List Nat) : Bool := decide (startsOf l v ≤ START_MAX ∧ Fold.FoldOK l v)
def hWotsX (ans : BitVec 256) : Nat := (ans.extractLsb' 0 144).toNat
def decodeHWots (l : Nat) (ans : BitVec 256) : Option (List Nat × Nat) :=
  let x := hWotsX ans
  if x < K_HIT_144 * htCarryT l * N_HTX l then some (unrankWots l (x % N_HTX l), x / N_HTX l % htCarryT l) else none
def decodeHWotsTarget (l target : Nat) (ans : BitVec 256) : Option (List Nat) :=
  match decodeHWots l ans with
  | some (v, c) => if c = target then some v else none
  | none => none

def accU (ok : List Nat → Bool) (l cr : Nat) : Judge := ⟨fun a => (decodeHWotsTarget l cr a).any ok, fun a => (decodeHWotsTarget l cr a).any fun ds => !ok ds⟩

end Alias29.Images.FieldTree.Sr
