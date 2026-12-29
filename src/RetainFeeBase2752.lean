namespace RetainPacked2752
set_option autoImplicit false

def ledgerRow : List (List Nat) → Nat → List Nat
  | [], _ => []
  | x::_, 0 => x
  | _::xs, n+1 => ledgerRow xs n

def first : List Int → Int
  | [] => 0
  | x::_ => x

def difference : List Int → List Int
  | [] => []
  | x::xs => (first xs - 256*x) :: difference xs

def iterateDiff : Nat → List Int → List Int
  | 0, xs => xs
  | n+1, xs => difference (iterateDiff n xs)

def basePrice (ledger : List (List Nat)) (j i : Nat) :=
  if 6 ≤ j then
    if i=0 then (1020 * 32400^2)^79 * 256^0 else 0
  else (first (iterateDiff i ((ledgerRow ledger j).map Int.ofNat))).toNat

theorem take_eq (ledger : List (List Nat)) (n j : Nat) (h : j < n) :
    ledgerRow (ledger.take n) j = ledgerRow ledger j := by
  induction j generalizing ledger n with
  | zero =>
    cases n with
    | zero => omega
    | succ n => cases ledger <;> rfl
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases ledger with
      | nil => rfl
      | cons x xs => exact ih xs n (by omega)

theorem six_eq (ledger : List (List Nat)) :
    basePrice (ledger.take 6) = basePrice ledger := by
  funext j i
  by_cases h : 6 ≤ j
  · simp only [basePrice, if_pos h]
  · simp only [basePrice, if_neg h, take_eq ledger 6 j (by omega)]

end RetainPacked2752
