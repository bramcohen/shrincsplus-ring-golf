import ShrinkTrimWindow2752
import ShrinkTrimPanel2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 30000

def requested (c : Nat) :=
  (List.range (29-c)).filter fun h => decide (4 ≤ h ∧ 5 ≤ c+h)

def selected (x : Values) (cs : List Nat) :=
  cs.all fun c => cells x out34 c (requested c)

theorem selected_cons {x : Values} {c : Nat} {cs : List Nat}
    (a : cells x out34 c (requested c) = true) (b : selected x cs = true) :
    selected x (c :: cs) = true := by
  unfold selected at *
  rw [List.all_cons, a, b]

theorem selected_nil (x : Values) : selected x [] = true := rfl

theorem early_restrict {x : Values}
    (ready : EarlyChain 34 1568 Early34.grid x)
    (p : selected x (List.range 6) = true) : EarlyWindow := by
  refine retarget ready ?_ ?_
  · intro c h mem
    have a := Finset.mem_filter.mp (Finset.mem_filter.mp mem).1
    exact Finset.mem_range.mp (Finset.mem_product.mp a.1).1
  · intro c h mem
    obtain ⟨a,b⟩ := Finset.mem_filter.mp mem
    have t := Finset.mem_filter.mp a
    have hc := Finset.mem_range.mp (Finset.mem_product.mp t.1).1
    have hh : c+h ≤ 28 := t.2.2.2
    have hm : h ∈ requested c :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true b⟩
    unfold selected at p
    have r := List.all_eq_true.mp p c (List.mem_range.mpr hc)
    unfold cells at r
    exact of_decide_eq_true (List.all_eq_true.mp r h hm)

theorem late_restrict (v : Cut) {x : Values}
    (ready : Chain 34 1024 56 (trim 34) (fun c h => c+h+Adaptive.loss v ≤ 34)
      (Adaptive.lateRoutes v) x)
    (p : panel x (Cap.lookup 3 34 Early34.grid v) (28-Adaptive.loss v) (List.range 29) = true) :
    Chain 34 1024 56 (trim 34) (fun c h => c+h+Adaptive.loss v ≤ 28)
      (Adaptive.lateRoutes v) (Cap.lookup 3 34 Early34.grid v) := by
  refine retarget ready ?_ ?_
  · intro c h hd
    change c+h+Adaptive.loss v ≤ 28 at hd
    change c+h+Adaptive.loss v ≤ 34
    omega
  · intro c h hd
    change c+h+Adaptive.loss v ≤ 28 at hd
    exact (panel_iff _ _ _ _).mp p c h (by omega) (by omega)

#print axioms selected_cons
#print axioms selected_nil
#print axioms early_restrict
#print axioms late_restrict
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Fusion.Direct
