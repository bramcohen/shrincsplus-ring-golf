import Uniform2754HighSourceOrderedEventOrdSourceRows

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

def mismatchAt (get : Nat → Nat) (lo n row : Nat) :=
  acc (fun i => if get ((lo+i)%2049) == row then 0 else 1) n

def above (row upper : Nat) :=
  acc (fun j => if field row 49 j ≤ field upper 49 j then 0 else 1) 26

def Band (get : Nat → Nat) (upper lo n : Nat) : Prop :=
  ∀ s, lo ≤ s → s < lo+n → ∀ j, j < 26 →
    field (get (s%2049)) 49 j ≤ field upper 49 j

theorem run {get : Nat → Nat} {upper lo n row : Nat}
    (hm : mismatchAt get lo n row = 0) (hu : above row upper = 0) :
    Band get upper lo n := by
  intro s hl hs j hj
  unfold mismatchAt at hm
  unfold above at hu
  have h := acc_zero hm (show s-lo < n by omega)
  rw [Nat.add_sub_of_le hl] at h
  have he := acc_zero hu hj
  split at h
  next hq =>
    rw [eq_of_beq hq]
    split at he
    · assumption
    contradiction
  contradiction

theorem concat {get : Nat → Nat} {upper lo n m : Nat}
    (h : Band get upper lo n) (t : Band get upper (lo+n) m) :
    Band get upper lo (n+m) := by
  intro s hl hs
  by_cases he : s < lo+n
  · exact h s hl he
  exact t s (Nat.le_of_not_lt he) (by omega)

#print axioms run
#print axioms concat
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
