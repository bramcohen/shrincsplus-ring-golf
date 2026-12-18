import Alias29PinWideBoth
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {q z u : ℕ} {key : X → Fin u} {M : H → ℚ} {T : ℕ → ℕ → ℚ}
def middle (g : H → Status) (r : H → Run) :=
  plainAfter g 7 r (fun _ => true)
abbrev Cost2 (H : Type) := (H → Run) → (H → Run) → Row H 7 → Row H 8 → ℚ
def budget2 (g : H → Status) (u q z : ℕ) (T : ℕ → ℕ → ℚ) (P : Cost2 H) :=
  ∀ r ∈ available u 7 g,∀ b ∈ available u 8 (middle g r),pairFunds u q z T g r b (P r b)
def price2 (g : H → Status) (u : ℕ) (P : Cost2 H) :=
  totalFee u 7 g fun r => totalFee u 8 (middle g r) fun b => avg fun x => avg (P r b x)
theorem lastSixteen [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j,∀ x ∈ S j,((p x).site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 7 (M j) (g j))
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    {P : Cost2 H} (price : budget2 g u q z T P)
    (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    {a : Fin 11} (hb : a.val ≤ 6) (d : Fin 4) :
    (∑ x ∈ Fintype.piFinset S,avg (later a d w (p ∘ x))) ≤ (∏ j,M j)*price2 g u P := by
  let f := fun x : H → Path => portion x w 7 q z * (portion x w 8 q z * finalValue w x)
  have low (x) : 0 ≤ f x :=
    mul_nonneg (portionNN ..) (mul_nonneg (portionNN ..) (finalNN ..))
  have pos (r) (hr : r ∈ available u 7 g) (b) (h : b ∈ available u 8 (middle g r)) :
      0 ≤ avg (fun x => avg (P r b x)) := by
    have l (x y) : 0 ≤ P r b x y := by simpa using price r hr b h x y ∅ (by simp)
    exact div_nonneg (sum_nonneg fun x _ =>
      div_nonneg (sum_nonneg fun y _ => l x y) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  refine le_trans (b:=∑ x ∈ Fintype.piFinset S,f (p ∘ x))
    (sum_le_sum fun _ _ => sixteen hq v hb) ?_
  unfold price2
  refine allRuns hu hw (by decide : 7<11) hp old f _ low ?_ ?_
  · intro r hr
    exact sum_nonneg fun b h => mul_nonneg
      (prod_nonneg fun _ _ => Paired.costPos ..) (pos r hr b h)
  intro r hr V A sv nv mv mid
  refine allRuns hu hw (by decide : 8<11) (fun j x hx => hp j x (sv j hx)) mid f _ low
    (pos r hr) ?_
  intro b h Z N sz nz mz last
  exact pairFunded hu hw old sv nv sz nz mv mz mid last cap (price r hr b h)
#print axioms lastSixteen
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
