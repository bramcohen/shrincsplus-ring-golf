import Alias29PinFlexClubSum
import Alias29PinFlexBasic
import Alias29PinFlexTotal
import Alias29PinAllBridge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable {u : ℕ} {key : X → Fin u} {M : ℚ} {U : Finset X}
inductive Port (p : X → Path) (key : X → Fin u) (w : Path) (U : Finset X) :
    Status → (Bool → ℚ) → Prop where
  | regular {v : Status} {M : ℚ} (old : Paired.History p key w U 9 M v) :
      Port p key w U (normalize v) (basicWeight v M)
  | group {i j : ℕ} {M : ℚ} {D : Finset ℤ} (h : Club p w U i j M) (l : 26 ≤ i)
      (cover : ∀ a ∈ U, ∃ x ∈ D,(p a).site (i+1+j)=target (frame w i) j x) :
      Port p key w U .pending (fun b => if b then reused i j M else D.card*M)
theorem Port.input {s : Status} {P : Bool → ℚ} (hu : Width u) (hw : (w.site 0).val < u)
    (k : Port p key w U s P) : Input p w U s P := by
  cases k with
  | regular h => exact basic hu hw h
  | group h l c => exact h.ticket l c
theorem mixedCost (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j,Port p key w (S j) (g j) (W j)) (T : ℕ → ℕ → ℚ)
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h) :
    (∑ a ∈ Fintype.piFinset S,avg (finalMean w (p ∘ a))) ≤ amount W g T := by
  refine finalCost ?_ T cap
  exact fun j => (old j).input hu hw
theorem mixedSuffix (hu : Width u) (hw : (w.site 0).val < u)
    (old : ∀ j,Port p key w (S j) (g j) (W j)) (T : ℕ → ℕ → ℚ)
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    {b : Fin 11} (hb : b.val ≤ 8) (d : Fin 4) :
    (∑ a ∈ Fintype.piFinset S,avg (later b d w (p ∘ a))) ≤ amount W g T :=
  (sum_le_sum (fun a _ => suffixEnd hb d (p ∘ a))).trans (mixedCost hu hw old T cap)
#print axioms mixedSuffix

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
