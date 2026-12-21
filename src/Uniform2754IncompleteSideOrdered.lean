import Uniform2754IncompleteSideSweep
namespace Uniform2754.SideEval.Wide

/-- The sequence of breakpoints runs from greatest to least. -/
def Ordered (f : Nat → Nat) {α : Type} (xs : List (Nat × α)) :=
  xs.Pairwise (fun x y => f y.1 ≤ f x.1)

theorem bleIf {α : Type} (a b : Nat) (x y : α) :
    (bif Nat.ble a b then x else y) = if a ≤ b then x else y := by
  have e := Nat.ble_eq (x := a) (y := b)
  cases h : Nat.ble a b <;> simp [←e,h]

theorem lookupCompact (a q : Nat) (hq : q ≤ a) (xs : Items) :
    lookup q (xs.dropWhile fun e => decide (a < e.1)) = lookup q xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨x,z⟩ := e
    by_cases h : a < x
    · have ne : ¬x ≤ q := by omega
      simp [List.dropWhile,lookup,h,ne,ih,bleIf]
    simp [List.dropWhile,h]

theorem lookupPrices (xs : Items) (h : Ordered id xs)
    (g : Nat → Nat) (scale q : Nat) :
    lookup q (prices g xs scale) = g (scale + tally (q+1) xs) := by
  induction xs generalizing scale with
  | nil => simp [prices,lookup,tally,bleIf]
  | cons e xs ih =>
    obtain ⟨x,z⟩ := e
    obtain ⟨all,tail⟩ := List.pairwise_cons.mp h
    by_cases le : x ≤ q
    · have zero : tally (q+1) xs = 0 := by
        clear ih tail h
        induction xs with
        | nil => rfl
        | cons e xs ih =>
          obtain ⟨y,v⟩ := e
          have hy : y ≤ x := all (y,v) (by simp)
          rw [tally,if_neg (by omega),Nat.zero_add]
          exact ih fun e he => all e (List.mem_cons_of_mem _ he)
      simp [prices,lookup,tally,le,show ¬q+1 ≤ x by omega,zero,bleIf]
    simp [prices,lookup,tally,le,show q+1 ≤ x by omega,ih tail,bleIf,Nat.add_assoc]

theorem memInsert (u : Nat × Items) (b : Nat) (v : Items) (xs : Live) :
    u ∈ insertEnd b v xs ↔ u = (b,v) ∨ u ∈ xs := by
  induction xs with
  | nil => simp [insertEnd]
  | cons y xs ih =>
    obtain ⟨a,z⟩ := y
    simp only [insertEnd]
    cases Nat.ble (start a) (start b) <;> simp [ih,or_left_comm]

theorem orderedInsert (b : Nat) (v : Items) (xs : Live) (h : Ordered start xs) :
    Ordered start (insertEnd b v xs) := by
  induction xs with
  | nil => simp [insertEnd,Ordered]
  | cons y xs ih =>
    obtain ⟨a,z⟩ := y
    obtain ⟨all,tail⟩ := List.pairwise_cons.mp h
    by_cases le : start a ≤ start b
    · have e : insertEnd b v ((a,z)::xs) = (b,v)::(a,z)::xs := by
        simp [insertEnd,bleIf,le]
      rw [e]
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact le
      exact Nat.le_trans (all u hu) le
    have e : insertEnd b v ((a,z)::xs) = (a,z)::insertEnd b v xs := by
      simp [insertEnd,bleIf,le]
    rw [e]
    refine List.pairwise_cons.mpr ⟨?_,ih tail⟩
    intro u hu
    rcases (memInsert _ _ _ _).mp hu with rfl | hu
    · exact Nat.le_of_lt (Nat.lt_of_not_ge le)
    exact all u hu

#print axioms orderedInsert
#print axioms lookupPrices
end Uniform2754.SideEval.Wide
