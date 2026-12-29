import RetainSmallFees2752

namespace RetainPacked2752.ShortMenu
open Low
set_option autoImplicit false
set_option maxHeartbeats 4000000

def segment (a b : Nat) (f : Nat → Nat) := add (fun j => f (a+j)) (b-a)

theorem on_range (f g : Nat → Nat) (n : Nat) (h : ∀ j, j < n → f j = g j) :
    add f n = add g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [add, add, ih (fun j hj => h j (by omega)), h n (by omega)]

theorem shorten (f : Nat → Nat) (a b n : Nat) (le : b ≤ n)
    (zero : ∀ j, j < n → (j < a ∨ b ≤ j) → f j = 0) :
    add f n = segment a b f := by
  have cut (m : Nat) (lo : b ≤ m) (hi : m ≤ n) : add f m = add f b := by
    induction m with
    | zero => rw [show b = 0 by omega]
    | succ m ih =>
      by_cases he : b = m+1
      · rw [he]
      rw [add, zero m hi (Or.inr (by omega)), Nat.add_zero, ih (by omega) (by omega)]
  rw [cut n le (by omega)]
  unfold segment
  by_cases h : b ≤ a
  · rw [Nat.sub_eq_zero_of_le h, add]
    exact sum_zero _ _ (fun j hj => zero j (by omega) (Or.inl (by omega)))
  have step (d : Nat) : add f (a+d) = add (fun j => f (a+j)) d := by
    induction d with
    | zero => exact sum_zero _ _ (fun j hj => zero j (by omega) (Or.inl hj))
    | succ d ih => rw [Nat.add_succ, add, ih, add]
  exact (congrArg (add f) (show b = a+(b-a) by omega)).trans (step (b-a))

def term (q p y s r : Nat) (left right : Nat → Bool) (F G : Panel) (a h : Nat) :=
  let e := p-a+s+r
  let j := y-(h-r)
  if r ≤ h ∧ a ≤ p ∧ h-r ≤ y ∧ j ≤ e then
    let L := if left a ∧ r ≤ a then binom h r else 0
    let R := if right e ∧ s+r ≤ e then descend (e-s) r else 0
    pay (L*R) (pay (elevate q a (F a h)) (elevate q e (G e j)))
  else 0

theorem zero (q p y s r : Nat) (left right : Nat → Bool) (F G : Panel) (a h : Nat)
    (bad : r > h ∨ p < a ∨ F a h = 0 ∨ left a = false ∨ right (p-a+s+r) = false) :
    term q p y s r left right F G a h = 0 := by
  unfold term
  dsimp only
  split
  · rename_i ok
    rcases bad with l|l|l|l|l
    · omega
    · omega
    · simp [pay, elevate, l]
    · simp [pay, l]
    · simp [pay, l]
  · rfl

def short (q M p y s : Nat) (F G : Panel) :=
  add (fun r => segment (max r M) (p+1) (fun a => segment r (a+1)
    (term q p y s r narrowSide narrowSide F G a))) (p+1)

theorem menu_eq (q M p y s : Nat) (F G : Bool → Panel)
    (hp : p ≤ q) (small : p+s ≤ 12) (front : Vanishes M (F false)) :
    menu q p y s F G = short q M p y s (F false) (G false) := by
  have vanish (l u : Nat → Bool) (h : l = wideSide ∨ u = wideSide) :
      add (fun r => sparse q p y s r l u (F true) (G true)) (q+1) = 0 := by
    apply sum_zero
    intro r _
    apply sum_zero
    intro a _
    apply sum_zero
    intro j hj
    apply zero q p y s r l u (F true) (G true) a j
    by_cases h₁ : r > j
    · exact Or.inl h₁
    by_cases h₂ : p < a
    · exact Or.inr (Or.inl h₂)
    rcases h with rfl|rfl
    · right; right; right; left
      exact decide_eq_false (by omega)
    · right; right; right; right
      exact decide_eq_false (by omega)
  rw [menu, vanish _ _ (Or.inl rfl), vanish _ _ (Or.inr rfl), Nat.add_zero, Nat.add_zero]
  let row := fun r a => term q p y s r narrowSide narrowSide (F false) (G false) a
  change add (fun r => add (fun a => add (row r a) (a+1)) (q+1)) (q+1) = _
  rw [shorten _ 0 (p+1) (q+1) (by omega) (by
    intro r _ hr
    apply sum_zero
    intro a _
    apply sum_zero
    intro j hj
    apply zero
    omega)]
  simp only [segment, Nat.sub_zero, Nat.zero_add, short]
  apply on_range
  intro r _
  rw [shorten _ (max r M) (p+1) (q+1) (by omega) (by
    intro a _ ha
    apply sum_zero
    intro j hj
    apply zero
    by_cases h : a < M
    · exact Or.inr (Or.inr (Or.inl (front a j h (by omega))))
    omega)]
  unfold segment
  apply on_range
  intro a _
  apply shorten
  · omega
  · intro j hj bad
    apply zero
    omega

def narrow (q M : Nat) (T : Tables) : Groups :=
  fun d m r b s p y D j a i =>
    if D ≤ q ∧ D+a ≤ 12 then
      short q M D i a (T.front d m r b false)
        (rearSum T r (limitAt q s p) s p y j false a)
    else menuGroups q T d m r b s p y D j a i

def price (q M : Nat) (ledger : List (List Nat)) (T : Tables) :=
  feeCalc q (basePrice ledger) (narrow q M T)

theorem price_eq (q M : Nat) (ledger : List (List Nat)) (T : Tables)
    (d : Fin 4) (m r b s p y h D : Nat) (front : Vanishes M (T.front d m r b false)) :
    price q M ledger T d m r b s p y h D = priceTables q ledger T d m r b s p y h D := by
  have eq : narrow q M T d m r b s p y D = menuGroups q T d m r b s p y D := by
    funext j a i
    unfold narrow
    split
    · rename_i ok
      exact (menu_eq q M D i a (T.front d m r b)
        (fun big => rearSum T r (limitAt q s p) s p y j big a) ok.1 ok.2 front).symm
    · rfl
  simp only [price, priceTables, feeCalc, eq]

end RetainPacked2752.ShortMenu
