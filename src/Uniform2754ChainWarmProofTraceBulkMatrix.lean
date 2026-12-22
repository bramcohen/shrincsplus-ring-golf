import Uniform2754ChainWarmProofTraceBulkProposal
namespace WarmCore.Intake.Light.Bulk
open Token WarmCore.Intake.Light.Stream
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 65536

abbrev Matrix := Nat → Nat → Nat → Nat

def oneRow (V : Cube) (T : Book) (q R low l : Nat) :=
  addN (fun h => addN (fun y =>
    if h+y < 26 ∧ low ≤ l+(h+y) then share (q-l) h y * lookup V T R l (h+y)
    else 0) (q-l-min (q-l) 2+1)) (min (q-l) 2+1)

def certified (V : Cube) (T : Book) (q : Nat) (M : Matrix) :=
  [1,large].all fun R => [0,10].all fun low =>
    (List.range (q+1)).all fun l => decide (M R low l = oneRow V T q R low l)

def multiply (M : Matrix) (R q low : Nat) (w : Nat → Nat) :=
  addN (fun l => w l * M R low l) (q+1)

theorem multiply_eq {V : Cube} {T : Book} {q : Nat} {M : Matrix}
    (ok : certified V T q M = true) (R low : Nat) (hR : R = 1 ∨ R = large)
    (hL : low = 0 ∨ low = 10) (w : Nat → Nat) :
    multiply M R q low w = cachedRows V T R q low w := by
  have e := List.all_eq_true.mp (List.all_eq_true.mp ok R (by simp [hR])) low (by simp [hL])
  have f (l : Nat) (hl : l ≤ q) : M R low l = oneRow V T q R low l :=
    of_decide_eq_true (List.all_eq_true.mp e l (List.mem_range.mpr (by omega)))
  have g (n : Nat) (hn : n ≤ q+1) :
      addN (fun l => w l * M R low l) n = addN (fun l => w l * oneRow V T q R low l) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [addN,addN,ih (by omega),f n (by omega)]
  simp only [multiply,cachedRows,Flow.atNat_eq]
  exact g _ (Nat.le_refl _)

def boundsOK (q : Nat) (M : Matrix) (debt : Nat → Nat) (fine : List Nat) :=
  decide (multiply M 1 q 0 debt < large ∧
    multiply M 1 q 10 (fun i => fine.getD i 0) < large)

def invoice (q : Nat) (M : Matrix) (debt : Nat → Nat) (fine closed : List Nat) (j : Nat) :=
  closed.getD j 0 +
    (up (Bits.part 1024 (multiply M large q 0 debt) j) (2^500) 1 +
     up (if q ≤ 9 then 0 else
       Bits.part 1024 (multiply M large q 10 (fun i => fine.getD i 0)) j) (2^500) 1)

theorem invoices {s : Setup} {n : Nat} {T : Book} {M : Matrix} {debt : Nat → Nat}
    {fine closed : List Nat} (ok : Ready (s.stage n) T)
    (good : certified (s.stage n) T s.q M = true)
    (bound : boundsOK s.q M debt fine = true) (w : Occupancy) (r : Bank) :
    (List.range (s.q+1)).map (pin s n w r debt fine closed) =
    (List.range (s.q+1)).map (invoice s.q M debt fine closed) := by
  have b : checks s n T debt fine = true := by
    simpa only [checks,boundsOK,multiply_eq good 1 0 (.inl rfl) (.inl rfl),
      multiply_eq good 1 10 (.inl rfl) (.inr rfl)] using bound
  apply (bills (s:=s) (n:=n) (closed:=closed) ok b w r).trans
  apply List.map_congr_left
  intro j _
  simp only [invoice,bill,multiply_eq good large 0 (.inr rfl) (.inl rfl),
    multiply_eq good large 10 (.inr rfl) (.inr rfl)]

def matrixData (xs : Array Nat) (R low l : Nat) :=
  xs[4*l + (if R=1 then 0 else 2) + (if low=0 then 0 else 1)]?.getD 0

open Lean Elab Term
elab "warmMatrix% " q:num : term => do
  let v := Cube16B7.data
  let mut rows := #[]
  for d in [:q.getNat+1] do
    let mut values := #[]
    for n in [:min (d+1) 26] do
      values := values.push (table large v (d-n) n)
      values := values.push (table 1 v (d-n) n)
    rows := rows.push values
  let t := fromBook rows
  let mut values := #[]
  for l in [:q.getNat+1] do
    for r in [1,large] do
      for low in [0,10] do
        values := values.push (mkRawNatLit (oneRow v t q.getNat r low l))
  return mkApp (Lean.mkConst ``matrixData) (← Meta.mkArrayLit (Lean.mkConst ``Nat) values.toList)

#print axioms invoices
end WarmCore.Intake.Light.Bulk
