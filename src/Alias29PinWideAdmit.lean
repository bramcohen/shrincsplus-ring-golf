import Alias29PinWideActual
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {a : H → Path} {s q z : ℕ} {c : H → Column} {y : Column}
def permits (a : H → Path) (w : Path) (s q z : ℕ) (D : Fin 4 → Prop) :=
  ∃ o,Roster s q z D (busy a w s) o ∧ meets a w s o
def test (a : H → Path) (w : Path) (s q z : ℕ) (r : Ranks H) :=
  permits a w s q z (deficit a w r s)
def loss (a : H → Path) (w : Path) (i : Fin 11) (x : Row H i) : Mask :=
  univ.filter fun d => ¬Direct (paths a) w (fun j => digitAt i.val (x.1 j)) (digitAt i.val x.2) (4*i.val+d.val)
theorem lost (a : H → Path) (w : Path) (i : Fin 11) (x : Row H i) (r : Ranks H) :
    deficit a w (put i x r) (4*i.val) = fun d => d ∈ loss a w i x := by
  have c : digitMask a w i.val (loss a w i x) x.1 x.2 := by
    intro d;simp [loss]
  have h := (stripMask a w (loss a w i x) i (put i x r).1 (put i x r).2).mpr
    (by simpa only [put,Function.update_self] using c)
  funext d
  exact propext ((not_congr (h d)).trans not_not)
def portion (a : H → Path) (w : Path) (i : Fin 11) (q z : ℕ) :=
  avg fun x : Row H i => Masks.ind (permits a w (4*i.val) q z (fun d => d ∈ loss a w i x))
theorem independent (i : Fin 11) (f : Ranks H → ℚ)
    (ok : ∀ x r,f (put i x r)=f r) :
    avg (fun r => if test a w (4*i.val) q z r then f r else 0) =
      portion a w i q z * avg f := by
  rw [Paired.expand i,portion,←avgRight]
  apply congrArg avg
  funext x
  simp only [test,lost,ok,Masks.ind]
  split <;> simp [avg]
theorem finalStable (i : Fin 11) (l : i.val ≤ 8) (x : Row H i) (r : Ranks H) :
    finalMean w a (put i x r)=finalMean w a r := by
  unfold finalMean;apply congrArg avg;funext c;apply congrArg avg;funext y
  have h (d : Fin 8) := unchanged (completePath w y) (fun j => completePath (a j) (c j))
    i x r (36+d.val) (by omega) (by omega)
  simp only [finalEight,h]
#print axioms independent
#print axioms finalStable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
