import Alias29ContactsPairStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired
open Contacts Finset Paths PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 9000
variable {H : Type} [Fintype H] [DecidableEq H]

def lastRole (e : Bool ↪ H) (j : H) : Option Bool :=
  if j=e false then some false else if j=e true then some true else none

def lastEvent (w : Path) (a : H → Path) (l : H → Option Bool) :=
  if ∀ j, forcedEnd w ((a j).site 44) (l j) then
    momentAt (w.site 44) (fun j => (a j).site 44) 1 else 0

def finish (w : Path) (incoming seen : Bool) (a : H → Path) :=
  if incoming then ∑ e : Bool ↪ H, lastEvent w a (lastRole e)
  else if seen then lastEvent w a (fun _ => none) else 0
def lastDue (w : Path) (g : H → Status) (π : H → Site → ℚ) (l : H → Option Bool) :=
  (∏ j,endRate (g j) (l j)) * endTotal w π l
def due (w : Path) (g : H → Status) (π : H → Site → ℚ) (incoming seen : Bool) :=
  if incoming then ∑ e : Bool ↪ H, lastDue w g π (lastRole e)
  else if seen then lastDue w g π (fun _ => none) else 0
theorem lastPos (w : Path) (a : H → Path) (l : H → Option Bool) :
    0 ≤ lastEvent w a l := by unfold lastEvent;split;exact momentPositive ..;exact le_rfl
theorem finishPos (w : Path) (incoming seen : Bool) (a : H → Path) :
    0 ≤ finish w incoming seen a := by
  unfold finish
  split_ifs
  · exact sum_nonneg fun _ _ => lastPos ..
  · exact lastPos ..
  exact le_rfl

variable {X : Type} [DecidableEq X] {p : X → Path} {u : ℕ} {key : X → Fin u} {w : Path}
theorem lastStep (hu : Width u) (hw : (w.site 0).val < u) (incoming seen : Bool)
    (F : (H → Status) → ℚ) (h : ∀ (g : H → Status) (π : H → Site → ℚ),
      (∀ j, Bounds (w.site 44) (π j) (g j).live.toNat (g j).guardRate) →
        due w g π incoming seen ≤ F g) :
    Advances p key w 11 (finish w incoming seen) F := by
  intro S M g _ old
  let π := fun j => distribution p (S j) (M j) (w.site 44)
  have z := h g π (fun j => (terminalLaw hu hw (old j)).1)
  have v (l : H → Option Bool) :
      (∑ a ∈ Fintype.piFinset S,lastEvent w (p ∘ a) l) ≤ (∏ j,M j) * lastDue w g π l := by
    rw [lastDue,←mul_assoc]
    exact endBound p hu hw old l
  apply le_trans _ (mul_le_mul_of_nonneg_left z
    (prod_nonneg fun j _ => (Nat.cast_nonneg _).trans (totalHistory hu hw (old j))))
  unfold finish due
  split_ifs
  · rw [sum_comm,mul_sum]
    exact sum_le_sum fun _ _ => v _
  · exact v _
  simp
#print axioms lastStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired
