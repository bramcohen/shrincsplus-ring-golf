import RetainColumns2752
import RetainYoung2752

namespace RetainPacked2752
open RetainBatch2752
set_option autoImplicit false

def inRange (q : Nat) (x : Output) :=
  decide (x.2.k+x.2.x+x.2.y+x.2.z ≤ q)

def regularGood (u b q : Nat) (x : Output) :=
  if inRange q x then regularColumns u b q x else []

def regularRest (u b q : Nat) (x : Output) :=
  if inRange q x then [] else regularList u b q x

def merged (u b q : Nat) (xs : Batch Output) (ys : Batch Entry) :=
  renderRows u b q (expand (regularGood u b q) xs ++ expand (freshColumns q) ys) ++
    expand (regularRest u b q) xs

theorem member_concat {α : Type} (f : Nat → Batch α) (n : Nat) (x : α × Nat)
    (hx : x ∈ concat f n) : ∃ j, j < n ∧ x ∈ f j := by
  induction n with
  | zero => simp [concat] at hx
  | succ n ih =>
    rw [concat, List.mem_append] at hx
    rcases hx with h | h
    · obtain ⟨j,hj,g⟩ := ih h
      exact ⟨j, by omega, g⟩
    · exact ⟨n, Nat.lt_succ_self _, h⟩

theorem member_young (u b q : Nat) (W : State → Nat) (x : Entry × Nat)
    (hx : x ∈ youngList u b q W) (hq : q ≤ 28) (r : Nat) : x.1.digits r ≤ 2^590 := by
  unfold youngList at hx
  obtain ⟨k,_,hk⟩ := member_concat _ _ _ hx
  obtain ⟨i,_,hi⟩ := member_concat _ _ _ hk
  obtain ⟨y,hy,h⟩ := member_concat _ _ _ hi
  obtain ⟨a,_,ha⟩ := member_concat _ _ _ h
  obtain ⟨t,_,ht⟩ := member_concat _ _ _ ha
  simp only [keep] at ht
  split at ht
  · contradiction
  rw [List.mem_singleton] at ht
  subst x
  simp only [newEntry, AgeWords.read]
  apply Nat.le_trans (Nat.le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _)))
  apply Nat.pow_le_pow_right (by decide)
  simp only [slots]
  omega

theorem same_value {α : Type} (F G : α → Nat) (xs : Batch α)
    (h : ∀ x ∈ xs, F x.1 = G x.1) : value F xs = value G xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [value, value, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]
    exact congrArg (fun t => x.2 * t + value G xs) (h x (by simp))

theorem add_value {α : Type} (F G H : α → Nat) (xs : Batch α)
    (h : ∀ x, F x + G x = H x) : value F xs + value G xs = value H xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [value, ← h, Nat.mul_add]
    omega

end RetainPacked2752
