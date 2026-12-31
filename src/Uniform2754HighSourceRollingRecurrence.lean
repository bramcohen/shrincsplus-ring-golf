import Uniform2754HighSourceRollingBlock
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Finset
noncomputable section
set_option maxHeartbeats 2700000
def lane (e : Bool) (w : Block) (p z : Census) :=
 ∑ j ∈ range (p.b+1), ∑ l ∈ range (p.c+p.d+1),
   reuse p.b p.c p.d j l * advance e w p z j l
structure Step where
 last : Bool
 source : Finset Census
 menu : Census → List Block
 valid : ∀ p ∈ source,∀ w ∈ menu p,w.valid
def entry (S : Step) (p z : Census) := ((S.menu p).map fun w => lane S.last w p z).sum
def roll (S : Step) (T : Table) : Table :=
 fun z => ∑ p ∈ S.source,T p * entry S p z
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
