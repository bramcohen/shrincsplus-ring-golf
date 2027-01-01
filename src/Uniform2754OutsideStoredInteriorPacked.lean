import Uniform2754OutsideTripleDepleteWholeProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
set_option maxHeartbeats 35000000
set_option maxRecDepth 35000

def pathRadix : ℕ := 64^29
def relevantAt (b : ℕ) := tokens.filter fun e => decide (WholeHits b e)
def childrenAt (b p : ℕ) := (relevantAt b).filter fun e => decide (p=0 ∨ ¬WholeHits (p-1) e)

private def tokensC : List (ℕ × ℕ) :=
  (List.range 10).flatMap fun i => (List.range (2^i+1)).map fun x => (i, x)
private def reachC (e : ℕ × ℕ) : ℕ := (2*e.2+1)*2^(9-e.1)
private def lowerC (e : ℕ × ℕ) : ℤ := (2*(e.2:ℤ)-1)*((2^(9-e.1) : ℕ) : ℤ)
private def wholeJumpC (e : ℕ × ℕ) : ℕ := (reachC e + 15) / 16
private def wholeHitsC (b : ℕ) (e : ℕ × ℕ) : Bool :=
  decide (lowerC e < (b * 16 : ℤ) + 37 ∧ b < wholeJumpC e)
private def relevantC (b : ℕ) : List (ℕ × ℕ) := tokensC.filter (wholeHitsC b)
private def childrenC (b p : ℕ) : List (ℕ × ℕ) :=
  (relevantC b).filter fun e => p == 0 || !wholeHitsC (p - 1) e

private def buildPackedRows : ℕ → List (List ℕ) → List (List ℕ)
  | 0, acc => acc
  | n + 1, acc =>
    let getVal (p' b' : ℕ) : ℕ :=
      if 62 ≤ b' then 1
      else ((acc.getD (b' - (n + 1)) []).getD p' 0)
    let row : List ℕ :=
      (List.range (n + 1)).map fun p =>
        if p = 0 then 0
        else pathRadix * ((childrenC n p).map fun e => getVal (n + 1) (wholeJumpC e)).sum
    buildPackedRows n (row :: acc)

private def packedRows : List (List ℕ) := eval% buildPackedRows 62 []

/-- Lookup only after a marker has been selected. -/
def packedLookup (p b : ℕ) : ℕ :=
  if 62 ≤ b then 1 else (packedRows.getD b []).getD p 0

def packedPaths (b p : ℕ) :=
  if 62 ≤ b then 1 else
    pathRadix * ((childrenAt b p).map fun e => packedLookup (b+1) (wholeJump e)).sum

def packedOK (b : ℕ) : Bool :=
  (relevantAt b).length ≤ 64 &&
    ((relevantAt b).map wholeJump).eraseDups.all (fun z =>
      packedLookup (b+1) z == packedPaths z (b+1))

theorem interiorPacked : ∀ b : Fin 62, packedOK b.val = true := by decide +kernel
#print axioms interiorPacked
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
