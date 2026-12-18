import Alias29PinEndSum
import Alias29PinEndRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Paired Finset PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 9000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : Finset X}
    {M : ℚ} {w : Path} {u : ℕ} {key : X → Fin u} {g : Status} {r : Run} {o : Option Pin}
def mature (g : Status) (r : Run) (o : Option Pin) :=
  (r.toll=1 → oldEnough (36+r.first8) g) ∧ (∀ e, o=some e → oldEnough (min e.1 44) g)
def density (g : Status) := (endUnits g:ℚ)/2048
def bits8 (r : Run) := (1:ℚ) / 2^(r.finalBit8-r.first8)
def simpleRun (g : Status) (r : Run) := (if r.toll=1 then density g else 1)*bits8 r
def simpleCost (g : Status) (r : Run) (o : Option Pin) := if o.isSome then density g else simpleRun g r
def simpleGuard (g : Status) (r : Run) :=
  if r=.dark then density g*(12*34070) else simpleRun g r*(4*34070)
theorem pinCap (hu : Width u) (old : Paired.History p key w S 9 M g)
    {t : ℕ} (l : 36 ≤ t) (h : t ≤ 44) (e : oldEnough t g) :
    startPin u 9 t g ≤ density g := by
  apply unitsBound hu l h e
  rintro a i rad m rfl
  exact Nat.one_le_iff_ne_zero.mpr (by
    have r := old.2.2.2.2.1.1
    unfold prepaid
    split <;> omega)
theorem runCap (hu : Width u) (old : Paired.History p key w S 9 M g)
    (v : r.valid8) (e : r.toll=1 → oldEnough (36+r.first8) g) :
    ordinaryFee u g r ≤ simpleRun g r := by
  rw [ordinaryFee,simpleRun,bits8,←mul_div_assoc,mul_one]
  apply div_le_div_of_nonneg_right _ (by positivity)
  split
  · rename_i t
    have z := Run.span8 v (by rintro rfl; contradiction)
    exact pinCap hu old (by omega) (by omega) (e t)
  exact le_rfl
theorem costCap (hu : Width u) (old : Paired.History p key w S 9 M g)
    (v : bandValid g r o) (e : mature g r o) :
    bandCost u g r o ≤ simpleCost g r o := by
  cases o with
  | none => exact runCap hu old v.1 e.1
  | some z =>
    have h := (v.2.2 z rfl).2
    exact pinCap hu old (by omega : 36 ≤ min z.1 44) (min_le_right _ _) (e.2 z rfl)
theorem guardCap (hu : Width u) (old : Paired.History p key w S 9 M g)
    (v : bandValid g r o) (e : mature g r o) :
    guardFee u g r ≤ simpleGuard g r := by
  rw [guardFee,simpleGuard]
  split
  · subst r
    have k := v.2.1
    have h : oldEnough 44 g := by
      cases g with
      | pending => trivial
      | centered => contradiction
      | released a i rad m =>
        obtain ⟨_,a1,a2,_⟩ := old.2
        change 4*a+i+1+8 ≤ 44
        omega
    exact mul_le_mul_of_nonneg_right (pinCap hu old (by decide) le_rfl h) (by positivity)
  exact mul_le_mul_of_nonneg_right (runCap hu old v.1 e.1) (by positivity)
#print axioms costCap
#print axioms guardCap
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
