import Uniform2754CompleteScore
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

namespace Auxiliary

open Reentry.Partial
variable {g : List Tile} {p : Fin 44} {m : Fin 8}

def carrierScore (i : Fin n) (p : Fin 44) (s : ℕ) (k : Fin 3) : Score n :=
  fun x _ z => Masks.ind (test i p s k x z)

theorem nearStart (v : Population k n p.val x) (h : g.length ≤ n)
    (near : Fin g.length) (key : g.get near = (generation g,size (generation g)))
    (a : Bucket n) (ha : a ∈ Fintype.piFinset (populationBatch v (fixedMarks g h))) :
    (firstFrame k x p.val).atSite (generation g)
      ((Event.path k (a (Fin.castLEEmb h near))).site (p.val+1+generation g))
      (1024+size (generation g)) := by
  have hm := (takeTicket _ _).mp (Fintype.mem_piFinset.mp ha (Fin.castLEEmb h near))
  have he : Reentry.Uniform2754.HighSource.occupied k x p.val (g.get near)
      (a (Fin.castLEEmb h near)) :=
    hm.2 ⟨(g.get near).1,(g.get near).2,Fin.castLEEmb h near⟩
      (List.mem_ofFn.mpr ⟨near,rfl⟩) rfl
  rw [key] at he
  exact he

/-- One fresh ticket suffices for the stopped carrier. On survival,
read the physical continuation from the selected side of the pair
starting at the common child. -/
theorem carrierCost (hi : p.val ≤ 27) (small : m.val < 7)
    (mem : g ∈ filtered k n p.val m.succ) (h : g.length ≤ n) (hn : 0 < n)
    (near : Fin g.length) (key : g.get near = (generation g,size (generation g))) :
    avg (drawPrice k n p.val g) ≤
      avg (fee k p h hn (carrierScore (Fin.castLEEmb h near) p (generation g) k)) := by
  have sz : m.succ.val < 8 := by rw [Fin.val_succ];omega
  have gen := (nearSlot mem sz).2.1
  have last : p.val+1+generation g < 44 := by omega
  apply transfer hi small mem h hn near key
  intro d hd x R _ y a ha
  have mark := nearStart (representative k hn p.isLt x R) h near key a ha
  rw [←avgConst (A:=Ticket) (Masks.ind _)]
  apply avgMono
  intro z
  exact indicMono (placedTest _ last hd a z mark)

#print axioms carrierCost
end Auxiliary
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
