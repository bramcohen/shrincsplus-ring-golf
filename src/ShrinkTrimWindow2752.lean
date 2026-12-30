import Uniform2754RimArithmeticEndIntervalChecked

/-! Shrink2752.md, degree 34 tables with a smaller message radius. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

namespace Adaptive
open Pool

theorem run_window (n M : Nat) (R : Support) (T U : Moments)
    (ok : R.all (fun z => charged z.2) = true)
    (e : needs M T U) (c h : Nat) (hc : c+h ≤ M) :
    run n 179 R T c h = run n 179 R U c h := by
  unfold run
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  unfold piece
  apply congrArg List.sum
  apply List.map_congr_left
  intro f hf
  have h₁ := List.mem_range.mp hf
  apply congrArg ((h.choose f : ℤ) * ·)
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have h₂ := List.mem_range.mp hi
  exact congrArg ((full n z.1 c f i) * ·)
    (message_radius M z.2 T U (List.all_eq_true.mp ok z hz) e i (h-f) (by omega))

#print axioms run_window
end Adaptive

namespace Fusion.Direct

theorem retarget {n w A : Nat} {T : Moments} {P Q : Need} {R : Adaptive.Support} {x y : Values}
    (a : Chain n w A T P R x)
    (sub : ∀ c h, Q c h → P c h)
    (agree : ∀ c h, Q c h → x c h = y c h) :
    Chain n w A T Q R y :=
  ⟨a.safe, fun c h hc hd => (a.result c h hc (sub c h hd)).trans (agree c h hd)⟩

abbrev LateWindow :=
  Eight (fun v => Chain 34 1024 56 (trim 34) (fun c h => c+h+Adaptive.loss v ≤ 28)
    (Adaptive.lateRoutes v) (Cap.lookup 3 34 Early34.grid v))

abbrev EarlyWindow :=
  Chain 34 1568 179 (Cap.lookup 3 34 Early34.grid)
    (fun c h => (c,h) ∈ leftToCheck 28) Adaptive.earlyRoutes out34

theorem inputs_window (a : LateWindow) :
    Adaptive.needs 28 (Cap.later 34) (Cap.lookup 3 34 Early34.grid) := by
  intro i j hij ha c h hd
  have hc : c+h ≤ 34 := by omega
  have hn : 34 ≤ 78 := by decide
  have sym (v : Cut) (r s : Nat) (h₀ : r+s ≤ 34) : trim 34 v.swap r s = trim 34 v r s := by
    rw [trim_eq _ hn h₀,trim_eq _ hn h₀,Cap.guards_swap 34 hn v r s h₀]
  have t := (a.get i j hij ha).finish (coveredRoutes.late.get i j hij ha)
  refine Eq.trans ?_ (table_ok t sym c h hc hd)
  exact Cap.block_congr 34 [5,4,3,2] 56 (Cap.guards 34) (trim 34) (i,j) c h hc
    (fun v r s hrs => (trim_eq v hn (hrs.trans hc)).symm)

theorem numerator_window (a : LateWindow) (b : EarlyWindow)
    (c h : Nat) (hc : c < 6) (hh : c+h ≤ 28) :
    numerator c h = (get (lookup candidate78 c) h : ℤ) := by
  refine fillD2 ?_ c h hc hh
  intro i j mem
  have small : i+j ≤ 28 := (Finset.mem_filter.mp (Finset.mem_filter.mp mem).1).2.2.2
  have h₁ : i+j ≤ 34 := by omega
  have hn : 34 ≤ 78 := by decide
  have sym (v : Cut) (r s : Nat) (_ : r+s ≤ 34) :
      Cap.lookup 3 34 Early34.grid v.swap r s = Cap.lookup 3 34 Early34.grid v r s := by
    simp only [Cap.lookup,Prod.fst_swap,Prod.snd_swap,min_comm v.2 v.1,max_comm v.2 v.1]
  refine Eq.trans ?_ (agrees28 i j mem)
  rw [Cap.numerator_eq 34 i j h₁ hn]
  apply congrArg (fun z : ℤ => (1020 * 32400^2)^(78-34) * z)
  have t := Adaptive.run_window 34 28 Adaptive.earlyRoutes _ _ Adaptive.early_charged
    (inputs_window a) i j small
  unfold Adaptive.run at t
  rw [Adaptive.plain_eq 34 _ _ _ _ _ Adaptive.earlyRoutes_ok (Cap.later_swap 34 hn) i j h₁,
    Adaptive.plain_eq 34 _ _ _ _ _ Adaptive.earlyRoutes_ok sym i j h₁] at t
  exact t.trans (table_ok (b.finish coveredRoutes.early) sym i j h₁ mem)

#print axioms retarget
#print axioms inputs_window
#print axioms numerator_window
end Fusion.Direct
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic
