import RetainTables2752

namespace RetainPacked2752.Low
set_option autoImplicit false
set_option exponentiation.threshold 65536
set_option maxHeartbeats 3000000

def Vanishes (M : Nat) (F : Panel) := ∀ a h, a < M → h ≤ a → F a h = 0

theorem sum_zero (f : Nat → Nat) (n : Nat) (h : ∀ i, i < n → f i = 0) :
    add f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [add, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem sparse_zero (q D y s r M : Nat) (l u : Nat → Bool) (F G : Panel)
    (deg : D < M) (front : Vanishes M F) :
    sparse q D y s r l u F G = 0 := by
  unfold sparse
  apply sum_zero
  intro a _
  apply sum_zero
  intro h hh
  dsimp only
  split
  · rename_i gate
    have z := front a h (by omega) (by omega)
    simp only [z, elevate, pay, Nat.zero_mul, Nat.mul_zero, ite_self]
  · rfl

theorem menu_zero (q D y s M : Nat) (F G : Bool → Panel)
    (deg : D < M) (front : ∀ big, Vanishes M (F big)) :
    menu q D y s F G = 0 := by
  have hz (big : Bool) (l u : Nat → Bool) :
      add (fun r => sparse q D y s r l u (F big) (G big)) (q+1) = 0 :=
    sum_zero _ _ (fun r _ => sparse_zero _ _ _ _ _ M _ _ _ _ deg (front big))
  rw [menu, hz, hz, hz]

theorem price_zero (q M : Nat) (ledger : List (List Nat)) (T : Tables) (d : Fin 4)
    (m r b s p y h D : Nat) (deg : D < M)
    (front : ∀ big, Vanishes M (T.front d m r b big)) :
    priceTables q ledger T d m r b s p y h D = 0 := by
  have rows (j : Nat) :
      rowNumerator q (q-s-p-(b-p)) h D j (basePrice ledger j)
        (menuGroups q T d m r b s p y D j) = 0 := by
    unfold rowNumerator
    apply sum_zero
    intro a _
    apply sum_zero
    intro i _
    have z : menuGroups q T d m r b s p y D j a i = 0 :=
      menu_zero q D i a M _ _ deg front
    simp only [z, Nat.zero_mul, pay, Nat.mul_zero, ite_self]
  have hd : 0 < feeDivisor q := by
    unfold feeDivisor
    repeat' first | apply Nat.mul_pos | apply Nat.pow_pos | decide
  unfold priceTables feeCalc
  dsimp only
  rw [sum_zero _ _ (fun j _ => rows j), Nat.zero_mul, Nat.zero_add]
  exact Nat.div_eq_of_lt (by omega)

def bottom (F : Panel) := decide (F 0 0 = 0 ∧ F 1 0 = 0 ∧ F 1 1 = 0)

theorem bottom_eq (F : Panel) (h : bottom F = true) : Vanishes 2 F := by
  simp only [bottom, decide_eq_true_eq] at h
  intro a i ha hi
  have cases : a = 0 ∧ i = 0 ∨ a = 1 ∧ i = 0 ∨ a = 1 ∧ i = 1 := by omega
  rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h.1
  · exact h.2.1
  · exact h.2.2

def trimmed (q : Nat) (ledger : List (List Nat)) (T : Tables) : Tariff :=
  fun d m r b s p y h D =>
    if D < 2 ∧ bottom (T.front d m r b false) ∧ bottom (T.front d m r b true)
    then 0
    else priceTables q ledger T d m r b s p y h D

theorem trimmed_eq (q : Nat) (ledger : List (List Nat)) (T : Tables) :
    trimmed q ledger T = priceTables q ledger T := by
  funext d m r b s p y h D
  rw [trimmed]
  split
  · rename_i gate
    symm
    apply price_zero q 2 _ _ _ _ _ _ _ _ _ _ _ gate.1
    intro big
    cases big
    · exact bottom_eq _ gate.2.1
    · exact bottom_eq _ gate.2.2
  · rfl

end RetainPacked2752.Low
