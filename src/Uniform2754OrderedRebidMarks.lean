import Uniform2754OrderedKeptDraw
import Uniform2754OrderedEarlyGrid
import Uniform2754OrderedGridNet
namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch



open Paired.Forest.Single Paired.Forest.Single.Prefix


open Contacts Paths Paired.Forest Paired.Forest.Single.Native Partial Paired Paired.Cut
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Short2755.Primary.RootGame.Alias29.Reentry.Cover (Tile)

variable {n j B : ℕ} {k : Fin 3} {m : Fin 9} {S : Schedule}
    {z : Core k} {A : Fin n → Finset (Core k)} {s : Ranks (Fin n)}
    {x : Ticket} {b : Bucket n}

def pinnedRole (k : Fin 3) (z : Core k) (j : ℕ) (t : Tile) (y : Core k) :=
  markAt (routeOf k y) (routeOf k z) j t.1 t.2

theorem pins_of_rebid (hj : j < 32) (short : m.val < 8)
    (hit : rebid j B z s A (uncharged S j m) x b) :
    ∃ g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span j) (m.val+3),
      ∃ f : Fin g.length ↪ Fin n, ∀ i, (draw k (b (f i))).1 ∈ A (f i) ∧
        pinnedRole k z j (g.get i) (draw k (b (f i))).1 := by
  obtain ⟨real,e⟩ := rebidApply s (uncharged S j m) x b hit
  obtain ⟨g,hg,f,_,marks⟩ := physicalCovered k j m short _ _ e.1
  have pre := activePrefix (z:=z) j (by omega) (draw k x).1 B s.2 x
  obtain ⟨len,fit⟩ := template_fits hg
  refine ⟨g,hg,f,fun i => ⟨real _,?_⟩⟩
  obtain ⟨sm,l,r⟩ := fit (g.get i) (List.get_mem _ _)
  have a := marks i
  unfold Reentry.Uniform2754.HighSource.occupied firstFrame at a
  unfold pinnedRole markAt Partial.frame
  refine ⟨l,r,?_⟩
  unfold Sibling at a ⊢
  rw [pre.1 j (by omega),pre.2 j (by omega)]
  rw [←drawSite k (activeBucket k B s b (f i)) _ (by omega)] at a
  simp only [activeBucket,activeTicket,Equiv.apply_symm_apply] at a
  exact a
#print axioms pins_of_rebid
end
end Uniform2754.PriceBridge.OrderedReserve
