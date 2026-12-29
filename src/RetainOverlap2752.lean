import RetainSmallFees2752

namespace RetainPacked2752.Overlap
open Low
set_option autoImplicit false
set_option maxHeartbeats 600000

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

def mixed (q p y s : Nat) (F G : Bool → Panel) (r a h : Nat) :=
  term q p y s r narrowSide narrowSide (F false) (G false) a h +
  (term q p y s r wideSide (fun _ => true) (F true) (G true) a h +
    term q p y s r narrowSide wideSide (F true) (G true) a h)

def ticket (q p y s : Nat) (F G : Bool → Panel) (r a h : Nat) :=
  let e := p-a+s+r
  let big := decide (12 < a ∨ 12 < e)
  pay (binom h r * descend (e-s) r)
    (pay (elevate q a (F big a h)) (elevate q e (G big e (y-(h-r)))))

theorem outside (q p y s : Nat) (F G : Bool → Panel) (r a h : Nat)
    (bad : ¬(r ≤ h ∧ a ≤ p ∧ h-r ≤ y ∧ y-(h-r) ≤ p-a+s+r)) :
    mixed q p y s F G r a h = 0 := by
  simp only [mixed, term, if_neg bad, Nat.zero_add]

theorem inside (q p y s : Nat) (F G : Bool → Panel) (r a h : Nat)
    (ha : r ≤ a) (gate : r ≤ h ∧ a ≤ p ∧ h-r ≤ y ∧ y-(h-r) ≤ p-a+s+r) :
    mixed q p y s F G r a h = ticket q p y s F G r a h := by
  have he : s+r ≤ p-a+s+r := by omega
  by_cases x : 12 < a
  · have u : ¬a ≤ 12 := by omega
    simp [mixed, term, ticket, gate, narrowSide, wideSide, x, u, ha, he, pay]
  have u : a ≤ 12 := by omega
  by_cases z : 12 < p-a+s+r
  · have w : ¬p-a+s+r ≤ 12 := by omega
    simp [mixed, term, ticket, gate, narrowSide, wideSide, x, z, u, w, ha, he, pay]
  have w : p-a+s+r ≤ 12 := by omega
  simp [mixed, term, ticket, gate, narrowSide, wideSide, x, z, u, w, ha, he, pay]

theorem merge_three (n : Nat) (f g h : Nat → Nat) :
    add f n + (add g n + add h n) = add (fun i => f i + (g i + h i)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [add]; omega

theorem menu_full (q p y s : Nat) (F G : Bool → Panel) :
    menu q p y s F G =
      add (fun r => add (fun a => add (mixed q p y s F G r a) (a+1)) (q+1)) (q+1) := by
  simp only [menu, sparse, merge_three]
  apply on_range; intro r _
  apply on_range; intro a _
  apply on_range; intro h _
  simp only [mixed, term]

def clipped (q p y s : Nat) (F G : Bool → Panel) :=
  let u := min q p + 1
  add (fun r => segment r u (fun a =>
    segment (r+(y-(p-a+s+r))) (min a (y+r)+1) (ticket q p y s F G r a))) u

theorem segment_congr (l u : Nat) (f g : Nat → Nat)
    (h : ∀ i, l ≤ i → i < u → f i = g i) : segment l u f = segment l u g :=
  on_range _ _ _ (fun j hj => h (l+j) (by omega) (by omega))

theorem clipped_eq (q p y s : Nat) (F G : Bool → Panel) :
    clipped q p y s F G = menu q p y s F G := by
  rw [menu_full]
  symm
  let U := min q p + 1
  have sm : U ≤ q+1 := by unfold U; omega
  rw [shorten _ 0 U (q+1) sm]
  · rw [segment]
    simp only [Nat.zero_add, Nat.sub_zero, clipped]
    apply on_range
    intro r _
    rw [shorten _ r U (q+1) sm]
    · apply segment_congr
      intro a ha hu
      rw [shorten _ (r+(y-(p-a+s+r))) (min a (y+r)+1) (a+1) (by omega)]
      · apply segment_congr
        intro h hl hh
        apply inside _ _ _ _ _ _ _ _ _ ha
        unfold U at hu
        omega
      · intro h _ bad
        apply outside
        omega
    · intro a hq bad
      apply sum_zero
      intro h hh
      apply outside
      unfold U at bad
      omega
  · intro r _ bad
    apply sum_zero
    intro a hq
    apply sum_zero
    intro h hh
    apply outside
    unfold U at bad
    omega

end RetainPacked2752.Overlap
