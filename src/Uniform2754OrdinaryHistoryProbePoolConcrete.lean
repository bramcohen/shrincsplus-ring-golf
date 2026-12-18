import Uniform2754OrdinaryHistoryProbePoolIndex
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


def futurePath (w : Path) (y z : List Bool) (b g : Bool) : Path :=
  let d (t : ℕ) :=
    if t < 36 then w.dir t else
    if t < 40 then y[t-36]?.getD false else
    if t < 44 then z[t-40]?.getD false else
    if t = 44 then b else if t = 45 then g else w.dir t
  ⟨fun n => Nat.rec (motive:=fun _ => Site) (w.site 0) (fun i x => step x (d i)) n,d,
    fun _ => rfl⟩

theorem firstFour (y : List Bool) (hy : y ∈ Tree.words 4) :
    [y[0]?.getD false,y[1]?.getD false,y[2]?.getD false,y[3]?.getD false] = y := by
  rw [memWords] at hy
  rcases y with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|t⟩⟩⟩⟩ <;> simp_all

theorem through36 (w : Path) (y z : List Bool) (b g : Bool) (t : ℕ) (ht : t ≤ 36) :
    (futurePath w y z b g).site t = w.site t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Path.follows,Path.follows,ih (by omega)]
    simp only [futurePath,if_pos (show t < 36 by omega)]

def futureRank (q : Vector11) (c : Col) (i j : UnitRank) : Ranks Vector11 :=
  ⟨Paths.ordinary,Paths.ordinary (Function.update (Function.update q 9 i) 10 j),
   fun d => PhysicalRanks.word d.2.2.1,PhysicalRanks.word c.2.2.1⟩

def futureTargets (w : Path) (q : Vector11) : Targets Vector11 where
  first y := futurePath w y [] false false
  second y z := futurePath w y z false false
  last y z c := futurePath w y z c.1 c.2.1
  rank _ _ c := futureRank q c 0 0
  early := fun y hy => firstFour y hy
  late := fun _ z hz => firstFour z hz
  guard₁ := fun _ _ _ => rfl
  guard₂ := fun _ _ _ => rfl
  goal := fun _ _ _ => rfl
  col := fun _ _ _ _ => rfl

def futureRouting (q : Vector11) : Routing Vector11 := fun _ _ => futureRank q

theorem futureAligned (w : Path) (q : Vector11) (v : Vector11 → ℚ)
    (one : ∑ p,v p = 1)
    (left : ∀ p a,v (Function.update p 9 a)=v p)
    (right : ∀ p a,v (Function.update p 10 a)=v p) :
    Aligned (futureTargets w q) v (futureRouting q) where
  front := fun y hy _ _ _ => firstFour y hy
  back := fun _ _ z hz _ => firstFour z hz
  helper := fun _ _ _ _ _ => weightedLaw v _ rfl one left right
  low := fun _ _ _ _ _ => rfl
  high := fun _ _ _ _ _ => rfl
  last := fun _ _ _ _ _ => rfl
  col := fun _ _ _ _ _ => rfl

#print axioms through36
#print axioms futureAligned
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
