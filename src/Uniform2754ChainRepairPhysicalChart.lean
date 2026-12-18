import Uniform2754ChainRepairPhysicalPools
import Uniform2754ChainRepairPhysicalUnsketch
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

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

open Wide.Repair.Hybrid
variable {g q f : ℕ} {M : Policies} {z : Lanes n} {b c : Bin n}

structure Chart (n : ℕ) where
  run : Fin n → Run
  mask : List (Fin 4)
  layout : List Hybrid.Sketch
  sizes : Sizes
  w : Rolling.Block
  P : Census
  j : ℕ
  r : ℕ
  k : ℕ

instance : DecidableEq (Chart n) := Classical.typeDecidableEq _

def chart (g s : ℕ) (b : Bin n) : Chart n :=
  ⟨b.Y.run,b.Y.mask,b.Y.row.map Hybrid.sketch,stType (b.sheet g s),b.Y.stat g s b.M,b.P,b.j,b.r,b.k⟩

theorem touched (ok : b.available g q f s M z) (i) (m : i∈b.M) :
    Hybrid.stamped i (b.Y.sheet g s) ≠ [] := by
  obtain ⟨u,_,_,rfl⟩ := ok
  rw [Body.sheet,stamped_eq]
  change u.visits g s i≠[]
  have h : (u.kinds g s i).tags=true := (mem_filter.mp m).2
  intro e
  simp only [Leg.kinds,view,e] at h
  split_ifs at h <;> contradiction

theorem chart_unique (hb : b.available g q f s M z) (hc : c.available g q f s M z)
    (e : chart g s b = chart g s c) (t : names (b.sheet g s)=names (c.sheet g s)) : b=c := by
  obtain ⟨t1,t2⟩ := names_eq t
  have hb' := hb
  have hc' := hc
  obtain ⟨u,_,hu,rfl⟩ := hb
  obtain ⟨v,_,hv,rfl⟩ := hc
  simp only [chart,Chart.mk.injEq,groupOf,body] at e
  obtain ⟨run,mask,layout,_,_,P,j,r,k⟩ := e
  have m : markers (u.kinds g s) u.next = markers (v.kinds g s) v.next := by
    ext i
    constructor
    · intro a; exact (t2 i (touched hb' i a)).mp a
    intro a
    exact ((names_eq t.symm).2 i (touched hc' i a)).mp a
  have one := hu.2.2.1
  have two := hv.2.2.1
  change (stamps s g u.mask u.row).map Prod.snd=(stamps s g v.mask v.row).map Prod.snd at t1
  rw [run,mask] at one
  rw [mask] at t1
  have row := schema_unique one two layout t1
  simp only [groupOf,body,run,mask,row,m,P,j,r,k]
#print axioms chart_unique
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

