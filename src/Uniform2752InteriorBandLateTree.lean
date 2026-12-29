import Mathlib

/-! Last roots of the interior schedule, Sites §2. The two
halves may choose their exterior marker or recurse. Equal sets
of markers are retained only once. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.EndTree
open Finset
set_option autoImplicit false

abbrev Mark := ℕ × ℤ
abbrev Term := Finset Mark
abbrev Family := Finset Term

def join (A B : Family) : Family :=
  (A ×ˢ B).image fun u => u.1 ∪ u.2

def tree (i : ℕ) (x : ℤ) : ℕ → Family
  | 0 => ∅
  | h+1 => join (insert {(i,x)} (tree (i+1) (2*x) h))
      (insert {(i,x+1)} (tree (i+1) (2*x+1) h))

def coord (n : ℕ) (a : Mark) := a.2 * 2^(n-a.1)

def Thin (n : ℕ) (z : ℤ) (A : Term) :=
  ∀ a ∈ A, ∀ b ∈ A, coord n a = z → coord n b = z → a = b

structure Box (n i : ℕ) (l r : ℤ) (A : Term) : Prop where
  age : ∀ a ∈ A, i ≤ a.1 ∧ a.1 < n
  inside : ∀ a ∈ A, l ≤ coord n a ∧ coord n a ≤ r
  left : Thin n l A
  right : Thin n r A

variable {n i : ℕ} {l c r : ℤ} {A B : Term}

theorem Box.widen (h : Box n (i+1) l r A) : Box n i l r A :=
  ⟨fun a ha => ⟨le_trans (Nat.le_succ _) (h.age a ha).1,(h.age a ha).2⟩,
    h.inside,h.left,h.right⟩

theorem Box.merge (u : Box n i l c A) (v : Box n i c r B) (p : l < c) (q : c < r) :
    Box n i l r (A ∪ B) := by
  constructor
  · intro a ha
    exact (mem_union.mp ha).elim (u.age a) (v.age a)
  · intro a ha
    rcases mem_union.mp ha with ha|ha
    · exact ⟨(u.inside a ha).1,(u.inside a ha).2.trans q.le⟩
    exact ⟨p.le.trans (v.inside a ha).1,(v.inside a ha).2⟩
  · have mem (a) (ha : a ∈ A ∪ B) (eq : coord n a = l) : a ∈ A :=
      (mem_union.mp ha).resolve_right fun hb => p.not_ge (eq ▸ (v.inside a hb).1)
    exact fun a ha b hb ea eb => u.left a (mem a ha ea) b (mem b hb eb) ea eb
  · have mem (a) (ha : a ∈ A ∪ B) (eq : coord n a = r) : a ∈ B :=
      (mem_union.mp ha).resolve_left fun hb => q.not_ge (eq ▸ (u.inside a hb).2)
    exact fun a ha b hb ea eb => v.right a (mem a ha ea) b (mem b hb eb) ea eb

theorem overlap (u : Box n i l c A) (v : Box n i c r B) : (A ∩ B).card ≤ 1 := by
  have eq (a) (ha : a ∈ A ∩ B) : coord n a = c :=
    le_antisymm (u.inside a (mem_inter.mp ha).1).2 (v.inside a (mem_inter.mp ha).2).1
  exact card_le_one.mpr fun a ha b hb =>
    u.right a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 (eq a ha) (eq b hb)

#print axioms overlap
end Short2755.Primary.RootGame.Alias29.Contacts.EndTree
