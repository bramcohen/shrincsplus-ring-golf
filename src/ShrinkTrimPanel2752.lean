import Uniform2754RimArithmeticEndIntervalBridge

/-! Shrink2752.md, independent numerical checks on a triangle. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct
set_option autoImplicit false

def cells (x y : Values) (c : Nat) (hs : List Nat) : Bool :=
  hs.all fun h => decide (x c h = y c h)

def row (x y : Values) (c m : Nat) : Bool :=
  cells x y c (List.range m)

def panel (x y : Values) (N : Nat) (cs : List Nat) : Bool :=
  cs.all fun c => row x y c (N+1-c)

theorem cells_split (x y : Values) (c : Nat) (hs : List Nat) (k : Nat) :
    cells x y c hs = true ↔
    cells x y c (hs.take k) = true ∧ cells x y c (hs.drop k) = true := by
  unfold cells
  rw [← Bool.and_eq_true, ← List.all_append, List.take_append_drop]

theorem panel_split (x y : Values) (N : Nat) (cs : List Nat) (k : Nat) :
    panel x y N cs = true ↔
    panel x y N (cs.take k) = true ∧ panel x y N (cs.drop k) = true := by
  unfold panel
  rw [← Bool.and_eq_true, ← List.all_append, List.take_append_drop]

theorem panel_iff (x y : Values) (N C : Nat) :
    panel x y N (List.range C) = true ↔
      ∀ c h, c < C → c+h ≤ N → x c h = y c h := by
  unfold panel row cells
  constructor
  · intro p c h hc hh
    have r := List.all_eq_true.mp p c (List.mem_range.mpr hc)
    exact of_decide_eq_true (List.all_eq_true.mp r h (List.mem_range.mpr (by omega)))
  · intro e
    apply List.all_eq_true.mpr
    intro c hc
    apply List.all_eq_true.mpr
    intro h hh
    apply decide_eq_true
    exact e c h (List.mem_range.mp hc) (by have := List.mem_range.mp hh; omega)

theorem late {x y : Values} {d : Nat}
    (p : panel x y (34-d) (List.range 35) = true)
    (c h : Nat) (hc : c+h ≤ 34) (hd : c+h+d ≤ 34) : x c h = y c h :=
  (panel_iff x y (34-d) 35).mp p c h (by omega) (by omega)

theorem early {x y : Values}
    (p : panel x y 34 (List.range 6) = true)
    (c h : Nat) (hc : c+h ≤ 34) (hd : c < 6) : x c h = y c h :=
  (panel_iff x y 34 6).mp p c h hd hc

#print axioms cells_split
#print axioms panel_split
#print axioms panel_iff
#print axioms late
#print axioms early
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct
