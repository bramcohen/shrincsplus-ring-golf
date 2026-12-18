import Alias29PinWideLong
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {u : ℕ} {key : X → Fin u} {n q z : ℕ} {T : ℕ → ℕ → ℚ}
def value16 (u : ℕ) (mark : Marks H) (P : (H → Status) → Cost2 H) : Amount H :=
  fun g r => let v := afterwards 6 g mark r
             price2 v u (P v)
def value12 (u : ℕ) (mark : Marks H)
    (P : (H → Status) → (H → Run) → Row H 8 → ℚ) : Amount H :=
  fun g r => let v := afterwards 7 g mark r
             totalFee u 8 v fun b => avg (P v b)
theorem bridge16 [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (hq : n ≤ q) (v : Wave.valid q z)
    (cap : ∀ k h,k+h ≤ n → table8 k h ≤ T k h)
    {P : (Fin n → Status) → Cost2 (Fin n)}
    (price : ∀ g,budget2 g u q z T (P g)) (mark : Marks (Fin n)) (d : Fin 4) :
    Bridge p key w 6 mark (suffixMean n 6 d w) (value16 u mark P) := by
  intro S M g hp old r V N sub ne model nx
  exact lastSixteen hu hw (fun j x hx => hp j x (sub j hx)) nx
    (by simpa using cap) (price (afterwards 6 g mark r)) (by simpa using hq) v (by decide : (6:Fin 11).val ≤ 6) d
theorem bridge12 [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (hq : n ≤ q) (v : Wave.valid q z)
    (cap : ∀ k h,k+h ≤ n → table8 k h ≤ T k h)
    {P : (Fin n → Status) → (Fin n → Run) → Row (Fin n) 8 → ℚ}
    (price : ∀ g,budget g u q z T (P g)) (mark : Marks (Fin n)) (d : Fin 4) :
    Bridge p key w 7 mark (suffixMean n 7 d w) (value12 u mark P) := by
  intro S M g hp old r V N sub ne model nx
  exact lastTwelve hu hw (fun j x hx => hp j x (sub j hx)) nx
    (by simpa using cap) (price (afterwards 7 g mark r)) (by simpa using hq) v (by decide : (7:Fin 11).val ≤ 7) d
#print axioms bridge12
#print axioms bridge16
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
