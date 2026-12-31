import Mathlib.Tactic.Eval
import Uniform2754OutsideTripleDepleteWholeProbe

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
set_option autoImplicit false
set_option maxHeartbeats 35000000
set_option maxRecDepth 35000

private abbrev PathRows := List (List (ℕ × ℕ))

private def probeTokens (a : ℕ) : List (ℤ × ℕ) :=
  (List.range 10).flatMap fun i =>
    (List.range (2^i+1)).filterMap fun x =>
      let l : ℤ := (2*(x:ℤ)-1)*2^(9-i)
      let z := ((2*x+1)*2^(9-i)+15)/16
      if l < (16*(a:ℤ)+37) ∧ a < z then some (l,z) else none

private def probeValue (rows : PathRows) (i t : ℕ) : ℕ :=
  if 62 ≤ t then 1 else
    match (rows.getD i []).find? (fun e => e.1 == t) with
    | none => 0
    | some e => e.2

private def prependProbe (a : ℕ) (rows : PathRows) : PathRows :=
  let keys := ((probeTokens a).map Prod.snd).eraseDups.filter (fun b => b < 62)
  (keys.map fun b =>
    let kids := (probeTokens b).filter fun e => 16*(a:ℤ)+37 ≤ e.1
    (b, 64^29 * (kids.map fun e => probeValue rows (b-a-1) e.2).sum)) :: rows

noncomputable section

private def pathRows : PathRows := eval% (List.range 62).foldr prependProbe []

def pathRadix : ℕ := 64^29
def relevantAt (b : ℕ) := tokens.filter fun e => decide (WholeHits b e)
def childrenAt (b p : ℕ) := (relevantAt b).filter fun e => decide (p=0 ∨ ¬WholeHits (p-1) e)

def packedLookup (p b : ℕ) : ℕ :=
  if p = 0 ∧ b < 62 then 0 else probeValue pathRows (p-1) b

def packedPaths (b p : ℕ) :=
  if 62 ≤ b then 1 else
    pathRadix * ((childrenAt b p).map fun e => packedLookup (b+1) (wholeJump e)).sum

def packedOK (b : ℕ) : Bool :=
  (relevantAt b).length ≤ 64 &&
    ((relevantAt b).map wholeJump).eraseDups.all (fun z =>
      packedLookup (b+1) z == packedPaths z (b+1))

theorem interiorPacked : ∀ b : Fin 62, packedOK b.val = true := by decide +kernel

#print axioms packedLookup
#print axioms packedPaths
#print axioms interiorPacked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
