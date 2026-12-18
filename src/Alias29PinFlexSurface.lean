import Alias29PinFlexMatrix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
theorem matrixCongr8 {f g u v : Run → ℚ}
    (h : ∀ r : Run,r.valid → f r=u r) (k : ∀ r : Run,r.valid → g r=v r)
    (c : Bool) (p : Bool → ℚ) : matrix8 c p f g = matrix8 c p u v := by
  have e (l : List Run) (hl : ∀ r ∈ l,r.valid) :
      l.map f=l.map u ∧ l.map g=l.map v :=
    ⟨List.map_congr_left (fun r hr => h _ (hl r hr)),List.map_congr_left (fun r hr => k _ (hl r hr))⟩
  obtain ⟨a,b⟩ := e still4 (by simp [still4,Run.valid])
  obtain ⟨d,i⟩ := e new4 (by simp [new4,Run.valid])
  obtain ⟨j,l⟩ := e thru4 (by simp [thru4,Run.valid])
  simp only [matrix8,partA8,partB8,partX8,partY8,a,b,d,i,j,l,
    h (.initial 4) le_rfl,k (.initial 4) le_rfl]
theorem kernelEq8 (P : Bool → ℚ) (g : Status) (B : Finset (Fin 8)) (a : Rank8 9) (b : Rank8 10) :
    kernel8 P g B a b = matrix8 g.live P (rate4 9 a (left8 B)) (rate4 10 b (right8 B)) := by
  rw [legEq8,matrixEq8 _ _ _ _ (dark8 B a b).1 (dark8 B a b).2]
  apply matrixCongr8
  · intro r hr;rw [rateEq4,leftEq8 B a hr]
  intro r hr;rw [rateEq4,rightEq8 B b hr]
def pairQuote8 (W : H → Bool → ℚ) (g : H → Status) :=
  ∑ B : Finset (Fin 8),avg fun a => avg fun b =>
    total8 B (∏ j,kernel8 (W j) (g j) B a b)
theorem pairEq8 (W : H → Bool → ℚ) (g : H → Status) : meanPay W g = pairQuote8 W g := by
  rw [collapse8,pairQuote8]
  apply sum_congr rfl
  intro B _
  rw [←reduceRank8 (fun a b => total8 B (∏ j,kernel8 (W j) (g j) B a b))]
  simp only [show slice8 W g B = (fun x => total8 B (∏ j,series8 (W j) (g j) B x)) from rfl,series8,atom8,cleanEq8,kernel8]
def surface8 (W : H → Bool → ℚ) (g : H → Status) (m n : Masks.Mask) :=
  avg fun a : Rank8 9 => avg fun b : Rank8 10 =>
    reward8 (degree4 m+degree4 n) (∏ j, matrix8 (g j).live (W j)
      (rate4 9 a m) (rate4 10 b n))
theorem surfaceEq8 (W : H → Bool → ℚ) (g : H → Status) :
    meanPay W g = ∑ m : Masks.Mask,∑ n : Masks.Mask,surface8 W g m n := by
  rw [pairEq8,pairQuote8,←Fintype.sum_prod_type' (surface8 W g),←pairMask8.sum_comp]
  apply sum_congr rfl
  intro B _
  simp only [kernelEq8,totalEq8]
  rfl
#print axioms surfaceEq8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
