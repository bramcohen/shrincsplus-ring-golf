import Uniform2754IncompleteSideNumbers

namespace Uniform2754.SideEval
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- Internal rows are always queried at a positive threshold. -/
def Agree (u v : Row) := ∀ a, 0 < a → u.read a = v.read a

inductive Paired : List (Nat × Row) → List (Nat × Row) → Prop where
  | nil : Paired [] []
  | cons {b u v xs ys} : b < 2048 → Agree u v → Paired xs ys →
      Paired ((b,u)::xs) ((b,v)::ys)

theorem Paired.filterAt {xs ys} (p : Paired xs ys) (hi : Nat) :
    Paired (xs.filter fun u => decide (start u.1 ≤ hi))
      (ys.filter fun u => decide (start u.1 ≤ hi)) := by
  induction p with
  | nil => exact .nil
  | @cons b u v xs ys hb h _ ih =>
    by_cases e : start b ≤ hi
    · simp only [List.filter_cons, e, decide_true, if_true]
      exact .cons hb h ih
    simp only [List.filter_cons, e, decide_false, Bool.false_eq_true, if_false]
    exact ih

def charges (f : Nat → Nat → Nat) (hi : Nat) (xs : List (Nat × Row)) :=
  xs.map fun u => (start u.1, f u.1 (u.2.read (hi+1)))

theorem Paired.tallies {xs ys} (p : Paired xs ys) (f g : Nat → Nat → Nat)
    (hi a : Nat) (same : ∀ b, b < 2048 → a ≤ start b → ∀ z, f b z = g b z) :
    tally a (charges f hi xs) = tally a (charges g hi ys) := by
  induction p with
  | nil => rfl
  | @cons b u v xs ys hb h _ ih =>
    simp only [charges,List.map_cons,tally] at ih ⊢
    rw [ih]
    by_cases e : a ≤ start b
    · rw [if_pos e,if_pos e,h _ (by omega),same b hb e]
    rw [if_neg e,if_neg e]

theorem agePosCheck : (List.range 2048).all
    (fun b => decide (0 < start b → 1 ≤ 10-(radius b).log2)) = true := by
  decide +kernel

theorem agePos {b : Nat} (hb : b < 2048) (h : 0 < start b) :
    1 ≤ 10-(radius b).log2 :=
  (of_decide_eq_true (List.all_eq_true.mp agePosCheck b (List.mem_range.mpr hb))) h

theorem sharedBuild (L h c p gap stop scale n : Nat)
    (small : stop < 2048) (hn : n ≤ stop) :
    let u := build start (fee 0 L h c p stop) gap stop scale n
    let v := build start (fee 1 L h c p stop) gap stop scale n
    Agree u.row v.row ∧ Paired u.pending v.pending := by
  induction n with
  | zero => exact ⟨fun _ _ => rfl,.nil⟩
  | succ n ih =>
    obtain ⟨eq,paired⟩ := ih (by omega)
    let r := stop-(n+1)
    have live := (Paired.cons (b := r+1) (by omega) eq paired).filterAt (r+gap)
    refine ⟨?_,live⟩
    intro a ha
    have same (b : Nat) (hb : b < 2048) (e : a ≤ start b) (z : Nat) :
        fee 0 L h c p stop b z = fee 1 L h c p stop b z := by
      simp only [fee,Nat.zero_le,if_true,agePos hb (by omega)]
    exact congrArg (Nat.add 0) (live.tallies _ _ _ a same)

/-- Only the last step uses the requested minimum age. -/
def sharedSide (m L h c p gap stop scale : Nat) :=
  match stop with
  | 0 => scale
  | n+1 =>
    let pre := build start (fee 1 L h c p (n+1)) gap (n+1) scale n
    (step start (fee m L h c p (n+1)) gap 0 pre).row.read 0

theorem sharedSideEq (m L h c p gap stop scale : Nat) (hm : m ≤ 1) (hs : stop < 2048) :
    sharedSide m L h c p gap stop scale = side m L h c p gap stop scale := by
  cases stop with
  | zero => simp [sharedSide,side,evaluate,build,Row.read,tally]
  | succ n =>
    simp only [sharedSide,side,evaluate,build,Nat.sub_self]
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · obtain ⟨eq,paired⟩ := sharedBuild L h c p gap (n+1) scale n hs (by omega)
      have live := (Paired.cons (b := 1) (by decide) eq paired).filterAt (0+gap)
      exact congrArg (Nat.add 0) (live.tallies (fee 0 L h c p (n+1))
        (fee 0 L h c p (n+1)) _ 0 (fun _ _ _ _ => rfl)).symm
    rfl

#print axioms sharedSideEq
#print axioms agePos
#print axioms Paired.tallies
end Uniform2754.SideEval
