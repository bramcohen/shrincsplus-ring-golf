import Uniform2754ChainRepairRotated
import Uniform2754ChainRepairInvolution
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open Paths
abbrev Aux := PhysicalRanks.Column

def tag (x : Rank) : PhysicalRanks.Rank := PhysicalRanks.rankEquiv.symm (splitRanks x).2
def setTag (x : Rank) (c : PhysicalRanks.Rank) : Rank :=
  splitRanks.symm ((splitRanks x).1,PhysicalRanks.rankEquiv c)

theorem tagNew (x : Rank) (c : PhysicalRanks.Rank) : tag (setTag x c)=c := by
  simp only [tag,setTag,Equiv.apply_symm_apply,Equiv.symm_apply_apply]

theorem tagPrev (x : Rank) (c : PhysicalRanks.Rank) : setTag (setTag x c) (tag x)=x := by
  simp only [tag,setTag,Equiv.apply_symm_apply]
  exact splitRanks.symm_apply_apply x

theorem digitsSame (x : Rank) (c : PhysicalRanks.Rank) : digit (setTag x c)=digit x := by
  simp only [digit,setTag,Equiv.apply_symm_apply]

abbrev Bonus (n : ℕ) := Aux × (Fin n → Aux)
abbrev Round (n : ℕ) := DrawRanks n × Tape × (Fin n → Seed)
def fstBits (c : Aux) : Pair := (c.1,c.2.1)
def refresh (v : DrawRanks n) (b : Bonus n) : DrawRanks n :=
  (setTag v.1 b.1.2.2,fun i => setTag (v.2 i) (b.2 i).2.2)

def restored (v : DrawRanks n) (t : Tape) (x : Fin n → Seed) : Bonus n :=
  (((taps t).1,(taps t).2,tag v.1),fun i =>
    ((taps (x i).2).1,(taps (x i).2).2,tag (v.2 i)))

def shift (b : Bonus n) (t : Tape) := swapEnds t (fstBits b.1)
def shifts (b : Bonus n) (x : Fin n → Seed) := fun i => rotate (x i) (fstBits (b.2 i))
def flip (z : Round n × Bonus n) : Round n × Bonus n :=
  ((refresh z.1.1 z.2,shift z.2 z.1.2.1,shifts z.2 z.1.2.2),restored z.1.1 z.1.2.1 z.1.2.2)

theorem reverse : Function.Involutive (flip (n:=n)) := by
  rintro ⟨⟨v,t,x⟩,b⟩
  refine Prod.ext (Prod.ext (Prod.ext (tagPrev _ _) (funext fun i => tagPrev _ _))
    (Prod.ext (swap_swap _ _) (funext fun i => twice _ _))) ?_
  refine Prod.ext (Prod.ext rfl (Prod.ext rfl (tagNew _ _))) ?_
  exact funext fun i => Prod.ext rfl (Prod.ext rfl (tagNew _ _))

theorem menuRefresh (q z s : ℕ) (v : DrawRanks n) (b : Bonus n) (A : Finset (Fin n)) (Y : Wide.Repair.Offer (Fin n)) :
    menu q z s (refresh v b) A Y=menu q z s v A Y := by
  simp only [menu,holes,refresh,digitsSame]
  rfl
#print axioms reverse
#print axioms menuRefresh
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

