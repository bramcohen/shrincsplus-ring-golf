import Alias29PinWideQuoted
import Alias29PinWidePlain
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {q z u : ℕ} {key : X → Fin u} {M : H → ℚ} {T : ℕ → ℕ → ℚ}
def budget (g : H → Status) (u q z : ℕ) (T : ℕ → ℕ → ℚ)
    (P : (H → Run) → Row H 8 → ℚ) :=
  ∀ r ∈ available u 8 g,funds u q z T (plainAfter g 8 r (fun _ => true)) r (P r)
theorem block [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j,∀ x ∈ S j,((p x).site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 8 (M j) (g j))
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    {P : (H → Run) → Row H 8 → ℚ} (price : budget g u q z T P) :
    (∑ a ∈ Fintype.piFinset S,portion (p ∘ a) w 8 q z * finalValue w (p ∘ a)) ≤
      (∏ j,M j)*totalFee u 8 g (fun r => avg (P r)) := by
  refine allRuns hu hw (by decide : 8<11) hp old
    (fun a => portion a w 8 q z * finalValue w a) _ (fun a =>
      mul_nonneg (portionNN ..) (finalNN ..)) ?_ ?_
  · intro r hr
    have h (x) : 0 ≤ P r x := by
      simpa using price r hr x ∅ (by simp)
    exact div_nonneg (sum_nonneg fun x _ => h x) (Nat.cast_nonneg _)
  intro r hr V N sub ne model next
  exact funded hu hw old sub ne model (m:=fun _ => true) next cap (price r hr)
theorem lastTwelve [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j,∀ x ∈ S j,((p x).site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 8 (M j) (g j))
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    {P : (H → Run) → Row H 8 → ℚ} (price : budget g u q z T P)
    (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    {b : Fin 11} (hb : b.val ≤ 7) (d : Fin 4) :
    (∑ a ∈ Fintype.piFinset S,avg (later b d w (p ∘ a))) ≤
      (∏ j,M j)*totalFee u 8 g (fun r => avg (P r)) := by
  refine le_trans ?_ (block hu hw hp old cap price)
  exact sum_le_sum fun _ _ => twelve hq v hb
#print axioms lastTwelve
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
