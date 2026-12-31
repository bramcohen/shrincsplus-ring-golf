import ExactMaskSheet2752

namespace Alias29.PairLite.Tape.P1
open _root_.Alias29.PairLite.Tape.P2Kernel.Tile
set_option maxHeartbeats 3000000

structure RunData where
  q : Nat
  D : Nat
  masks : List Nat
  sheets : List Compact.Sheet

namespace RunData
def choice (p : RunData) (b : Nat) := p.masks.getD (10-b) 0
def plan (p : RunData) : Program := fun b => chooseMask (p.choice b)
def table (p : RunData) (n : Nat) := p.sheets.getD n ([],[],0)
def prior (p : RunData) : Nat → Rates
  | 0 => memo (fastFinish p.q)
  | n+1 => fromSheet p.q (10-n) (p.choice (10-n))
      (joinedStep 16 (10-n) p.q p.D (prior p n)) (p.table n)

def rawAt (p : RunData) (n : Nat) :=
  joinedStep 16 (10-n) p.q p.D (p.prior n)
def target (p : RunData) (n : Nat) := Compact.output (10-n) (p.table n)
def Valid (p : RunData) (n : Nat) :=
  wideOK p.q (p.rawAt n) (p.target n) = true ∧
    rowsOK (p.choice (10-n)) (p.rawAt n) (p.target n) 0 81 = true

theorem covered (p : RunData) (h : ∀ i, i < 9 → p.Valid i)
    (n : Nat) (hn : n ≤ 9) : Below (play p.plan p.q p.D n) (p.prior n) := by
  induction n with
  | zero =>
    rw [play, prior, memoEq, fastFinishEq]
    exact fun _ _ _ _ _ _ => le_rfl
  | succ n ih =>
    have v := h n (by omega)
    rw [prior]
    exact sheetStep (q := p.q) (D := p.D) (n := n) (K := p.plan)
      (z := p.choice (10-n)) (B := p.prior n) (S := p.table n)
      rfl (ih (by omega)) v.1 v.2
#print axioms covered

def rangeOK (p : RunData) (n : Nat) (xs : List Nat) (i : Nat) :=
  rowsOK (p.choice (10-n)) (p.rawAt n) (p.target n)
    ((0::xs).getD i 81) (xs.getD i 81)

theorem byRanges (p : RunData) (n : Nat) (xs : List Nat)
    (w : wideOK p.q (p.rawAt n) (p.target n) = true)
    (v : ∀ i, i ≤ xs.length → p.rangeOK n xs i = true) : p.Valid n := by
  refine ⟨w, ?_⟩
  have h (i : Nat) (hi : i ≤ xs.length) :
      rowsOK (p.choice (10-n)) (p.rawAt n) (p.target n) 0 (xs.getD i 81) = true := by
    induction i with
    | zero => exact v 0 hi
    | succ i ih => exact rowsOK_join (ih (by omega)) (v (i+1) hi)
  have e := h xs.length (Nat.le_refl _)
  simpa only [List.getD, List.getElem?_eq_none (Nat.le_refl xs.length), Option.getD] using e
#print axioms byRanges

-- Candidates are checked only by wideOK and rowsOK.
def buildAt (q D b : Nat) (prev : Rates) : Compact.Sheet :=
  let B := Compact.load (Compact.data q prev)
  let A := Compact.tab 6 fun k =>
    Compact.pack3 416 (q+1-k) fun d f =>
      if d < D then 0 else arrival 16 b B f k d
  (Compact.locals 16 b q D B A, A.toList, Compact.wide 16 b q B)

def generate (q D : Nat) (ms : List Nat) : Nat → Rates → List Compact.Sheet
  | 0, _ => []
  | n+1, B =>
    let S := buildAt q D (n+2) B
    let P := chooseMask (ms.getD (8-n) 0)
    S :: generate q D ms n (directOrWide P (Compact.output (n+2) S))

end RunData
end Alias29.PairLite.Tape.P1

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
open Contacts Batch Paired _root_.Alias29.PairLite Tape.P1

theorem ofRunData (p : RunData) (h : ∀ i, i < 9 → p.Valid i)
    (u : ∀ k : Fin 3, Tape.P1.opening (Event.width k) p.q p.D (p.prior 9)
      ≤ raised k.val p.q * (Event.width k)^p.q) : ReplayBound p.q :=
  ⟨p.D, p.prior 9, p.plan, p.covered h 9 (by decide), u⟩
#print axioms ofRunData
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.PairedLow
