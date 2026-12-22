import Uniform2754IncompleteSideLive
namespace Uniform2754.SideEval.Wide

/-- Two live lists give the same answers to every remaining query. -/
inductive Matches (a : Nat) : Live → Live → Prop where
  | nil : Matches a [] []
  | cons {b x y xs ys} : (∀ q ≤ a, lookup q x = lookup q y) → Matches a xs ys →
      Matches a ((b,x)::xs) ((b,y)::ys)

variable {a : Nat} {xs ys : Live}

theorem Matches.lower (h : Matches a xs ys) {q : Nat} (hq : q ≤ a) : Matches q xs ys := by
  induction h with
  | nil => exact .nil
  | cons eq _ ih => exact .cons (fun i hi => eq i (Nat.le_trans hi hq)) ih

theorem Matches.insert (h : Matches a xs ys) (b : Nat) (v : Items) :
    Matches a (insertEnd b v xs) (insertEnd b v ys) := by
  induction h with
  | nil => exact .cons (fun _ _ => rfl) .nil
  | cons eq t ih =>
    rw [insertEnd,insertEnd,bleIf,bleIf]
    split
    · exact .cons (fun _ _ => rfl) (.cons eq t)
    exact .cons eq ih

theorem Matches.trimmed (h : Matches a xs ys) (hi : Nat) :
    Matches a (trim hi xs) (trim hi ys) := by
  induction h with
  | nil => exact .nil
  | cons eq t ih =>
    rw [trim,trim,bleIf,bleIf]
    split
    · exact .cons eq t
    exact ih

theorem Matches.drop (h : Matches a xs ys) :
    Matches a (xs.map fun u => (u.1,u.2.dropWhile fun e => decide (a < e.1))) ys := by
  induction h with
  | nil => exact .nil
  | cons eq _ ih =>
    exact .cons (fun q hq => (lookupCompact a q hq _).trans (eq q hq)) ih

theorem Matches.filtered (h : Matches a xs ys) (b : Nat) :
    Matches a (xs.filter fun u => u.1 != b) (ys.filter fun u => u.1 != b) := by
  induction h with
  | nil => exact .nil
  | @cons i x y xs ys eq _ ih =>
    simp only [List.filter_cons]
    split
    · exact .cons eq ih
    exact ih

theorem Matches.collected (h : Matches a xs ys) (stride r lo : Nat) :
    collect stride r lo a xs = collect stride r lo a ys := by
  induction h with
  | nil => rfl
  | cons eq _ ih =>
    rw [collect,collect,eq a (Nat.le_refl _),ih]

structure Related (a : Nat) (s t : Frame) : Prop where
  row : s.1 = t.1
  live : Matches a s.2.1 t.2.1
  ok : s.2.2 = t.2.2

variable (cost : Nat → Nat → Nat) (fits : Nat → Nat → Bool) (scale stride gap : Nat)

theorem advanceRel {s t : Frame} {r : Nat} (h : Related (r+1+gap) s t) :
    Related (r+gap) (advance cost fits scale stride gap r s)
      (advance cost fits scale stride gap r t) := by
  have hl := ((h.live.lower (show r+gap ≤ r+1+gap by omega)).trimmed (r+gap)).insert
    (r+1) (prices (cost (r+1)) t.1 scale)
  simp only [advance,h.row,h.ok]
  have he := hl.collected stride r (if r = 0 then 0 else start r-gap+gap+1)
  exact ⟨he,hl,by rw [he]⟩

#print axioms advanceRel
end Uniform2754.SideEval.Wide
