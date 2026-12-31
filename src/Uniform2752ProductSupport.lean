import Uniform2752FinalPProductStore

namespace Uniform2752ProductSupport
open Uniform2754.ChainCompact.Mix Uniform2754.ChainDetailed.Product
set_option autoImplicit false
set_option maxHeartbeats 1500000

def child (s : State) (t l a b w : Nat) : State :=
  ⟨s.k+t+l-a-b, s.y+b, a, s.x, w⟩

def room (q : Nat) (s : State) (t l : Nat) :=
  min q 9 - s.k - s.x - s.y - (t+l)

def endpoint (q j : Nat) (s : State) (t l w : Nat) : Prop :=
  if 3 ≤ j ∧ j ≤ 9 then w = 0 ∨ w = room q s t l
  else w = s.h - l
theorem room_le (q : Nat) (s : State) (t l : Nat)
    (fresh : l ≤ s.h) (cap : s.k+s.x+s.y+s.h+t ≤ min q 9) :
    s.h-l ≤ room q s t l := by
  unfold room
  omega

theorem projected (q j : Nat) (s : State) (t l a b w : Nat)
    (parent : Supported q j s) (step : j < 11)
    (fresh : l ≤ s.h) (cap : s.k+s.x+s.y+s.h+t ≤ min q 9)
    (live : s.k+t+l ≤ 8) (exit : a+b ≤ s.k+t+l)
    (hw : endpoint q j s t l w) :
    Supported q (j+1) (child s t l a b w) := by
  have lim := room_le q s t l fresh cap
  have le : w ≤ room q s t l := by
    unfold endpoint at hw
    split at hw <;> omega
  have init := parent.2.2.2
  have root : j = 0 → s.x = 0 ∧ s.h = 0 := by
    intro hj
    rw [if_pos hj] at init
    exact ⟨init.2.1, init.2.2.2.1⟩
  have first : j = 1 → s.h = 0 := by
    intro hj
    rw [if_neg (show j ≠ 0 by omega), if_pos hj] at init
    exact init.1
  unfold endpoint room at hw
  unfold room at le
  refine ⟨by omega, ?_, ?_, ?_⟩
  · simp only [child]
    omega
  · simp only [count, child]
    omega
  · simp only [child]
    by_cases h0 : j = 0
    · obtain ⟨hx, hh⟩ := root h0
      rw [if_neg (by omega : ¬ (3 ≤ j ∧ j ≤ 9))] at hw
      simp [h0, hx, hw, hh]
    by_cases h1 : j = 1
    · have hh := first h1
      rw [if_neg (by omega : ¬ (3 ≤ j ∧ j ≤ 9))] at hw
      simp [h1, hw, hh]
    rw [if_neg (by omega : j+1 ≠ 0), if_neg (by omega : j+1 ≠ 1),
        if_neg (by omega : j+1 ≠ 2)]
    split
    · trivial
    · rw [if_pos (by omega : 3 ≤ j ∧ j ≤ 9)] at hw
      omega

theorem digit_lt (d n a u : Nat) (ha : a ≤ n)
    (hu : u < (n-a+d).choose d) :
    skip (d+1) n a + u < (n+(d+1)).choose (d+1) := by
  have eq := skip_le (d+1) n a ha
  rw [← Nat.add_assoc (n-a) d 1, Nat.choose_succ_succ] at eq
  omega

theorem digit_sep (d n a b u : Nat) (hab : a < b) (hb : b ≤ n)
    (hu : u < (n-a+d).choose d) :
    skip (d+1) n a + u < skip (d+1) n b := by
  have ea := skip_le (d+1) n a (by omega)
  have eb := skip_le (d+1) n b hb
  have mono : (n-b+(d+1)).choose (d+1) ≤ (n-a+d).choose (d+1) :=
    Nat.choose_le_choose _ (by omega)
  rw [← Nat.add_assoc (n-a) d 1, Nat.choose_succ_succ] at ea
  omega

theorem digit_eq (d n a b u v : Nat) (ha : a ≤ n) (hb : b ≤ n)
    (hu : u < (n-a+d).choose d) (hv : v < (n-b+d).choose d)
    (he : skip (d+1) n a + u = skip (d+1) n b + v) :
    a = b ∧ u = v := by
  rcases lt_trichotomy a b with h|h|h
  · have := digit_sep d n a b u h hb hu
    omega
  · subst b
    exact ⟨rfl, Nat.add_left_cancel he⟩
  · have := digit_sep d n b a v h ha hv
    omega

theorem rank_unique (n : Nat) (s r : State)
    (hs : count s ≤ n) (hr : count r ≤ n) (he : rank n s = rank n r) :
    s = r := by
  unfold count at hs hr
  simp only [rank, Nat.add_assoc] at he
  have s1 : s.w < (n-s.k-s.x-s.y-s.h+1).choose 1 := by
    rw [Nat.choose_one_right]
    omega
  have s2 := digit_lt 1 (n-s.k-s.x-s.y) s.h s.w (by omega) s1
  have s3 := digit_lt 2 (n-s.k-s.x) s.y _ (by omega) s2
  have s4 := digit_lt 3 (n-s.k) s.x _ (by omega) s3
  have r1 : r.w < (n-r.k-r.x-r.y-r.h+1).choose 1 := by
    rw [Nat.choose_one_right]
    omega
  have r2 := digit_lt 1 (n-r.k-r.x-r.y) r.h r.w (by omega) r1
  have r3 := digit_lt 2 (n-r.k-r.x) r.y _ (by omega) r2
  have r4 := digit_lt 3 (n-r.k) r.x _ (by omega) r3
  obtain ⟨hk, e3⟩ := digit_eq 4 n s.k r.k _ _ (by omega) (by omega) s4 r4 he
  rw [← hk] at e3 r3 r2 r1
  obtain ⟨hx, e2⟩ := digit_eq 3 (n-s.k) s.x r.x _ _ (by omega) (by omega) s3 r3 e3
  rw [← hx] at e2 r2 r1
  obtain ⟨hy, e1⟩ := digit_eq 2 (n-s.k-s.x) s.y r.y _ _ (by omega) (by omega) s2 r2 e2
  rw [← hy] at e1 r1
  obtain ⟨hh, hw⟩ := digit_eq 1 (n-s.k-s.x-s.y) s.h r.h _ _ (by omega) (by omega) s1 r1 e1
  cases s
  cases r
  rw [State.mk.injEq]
  exact ⟨hk, hx, hy, hh, hw⟩

#print axioms room_le
#print axioms projected
#print axioms digit_lt
#print axioms digit_sep
#print axioms digit_eq
#print axioms rank_unique

end Uniform2752ProductSupport
