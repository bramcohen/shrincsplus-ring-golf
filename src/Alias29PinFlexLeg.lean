import Alias29PinFlexDegree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}
def kernel8 (P : Bool → ℚ) (g : Status) (B : Finset (Fin 8)) (a : Rank8 9) (b : Rank8 10) : Series8 :=
  ∑ z ∈ choices8 g,AddMonoidAlgebra.single (deg8 z)
    (bits8 z.2.1 * P z.1 *
      (rowTest8 z.2.1 B 9 0 a * rowTest8 z.2.1 B 10 4 b))
def legSeries8 (c : Bool) (P : Bool → ℚ) (f g : Run → ℚ) : Series8 :=
  ((legs8 c).map (fun z => AddMonoidAlgebra.single (exponent8 z)
    (P z.1 * f z.2.1 * g z.2.2.1))).sum
theorem legEq8 (P : Bool → ℚ) (g : Status) (B : Finset (Fin 8)) (a : Rank8 9) (b : Rank8 10) :
    kernel8 P g B a b = legSeries8 g.live P (firstFee8 B a) (secondFee8 B b) := by
  rw [kernel8,←choicesEq8,List.sum_toFinset _ (legsUnique _),List.map_map,legSeries8]
  apply congrArg List.sum
  apply List.map_congr_left
  intro z hz
  have ok := legsOk _ _ hz
  have d : deg8 (combine8 z)=exponent8 z := exponentEq8 _ _ hz
  have e : ∀ i : Fin 4,(combine8 z).2.1.atSlot (0+i.val)=z.2.1.atSlot (0+i.val) :=
    fun i => by simpa using (ok.2 i).1
  simp only [Function.comp_apply,d,halfEq8 ok,rowSame8 e B 9 a,
    tailSame8 (fun i => (ok.2 i).2) B b,firstFee8,secondFee8]
  congr 1
  change _ * P z.1 * _ = _
  ring
#print axioms legEq8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
