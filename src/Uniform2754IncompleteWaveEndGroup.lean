import Uniform2754IncompleteWaveEndFit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {s S F U V : Finset (Fin n)}

def restrictGuard (sub : V ⊆ s) (z : EndRow s) : EndRow V :=
  fun j => z (j.map fun i => ⟨i.val,sub i.property⟩)

theorem restrictDraw (sub : V ⊆ s) (inc : S ∪ F ⊆ V) (z : EndRow s)
    (p : Price) (bs : List Bool) :
    drawTotal p 36 bs S F U (restrictGuard sub z) = drawTotal p 36 bs S F U z := by
  unfold drawTotal
  refine sum_congr rfl fun d _ => sum_congr rfl fun T h => ?_
  have m := (union_subset_union (mem_powersetCard.mp h).1 (Subset.refl F)).trans inc
  rw [drawGroup,dif_pos m,drawGroup,dif_pos (m.trans sub)]
  rfl

namespace Itinerary
variable {i : Itinerary n} {k : Fin 3} {r : Ticket} {b : Bucket n} {a : Ending n}

def inDraw (i : Itinerary n) (p : Price) (bs : List Bool) (z : EndRow i.endSet)
    (e : Shape n) :=
  let F := i.ledger.freshSet 36 i.endSet
  ∃ d ∈ range (min i.ledger.survivors.card (4-F.card)+1),
    ∃ T ∈ i.ledger.survivors.powersetCard d, i.ledger.inGroup p 36 bs i.endSet ∅ T F z e

theorem Closed.inDraw (h : i.Closed k r b a) (small : n ≤ 28)
    (p : Price) (z : EndRow i.endSet) (zt : z none = GuardTile.digit r.2)
    (zh : ∀ j : i.endSet, z (some j) = GuardTile.digit (b j.val).2) :
    i.inDraw p (readBits r 36 8) z a.e := by
  have v := h.fin.ending
  obtain ⟨T,inc,cap,g⟩ := v.forced.guard
  have rank := card_le_card inc
  have sub : T ∪ newcomer k r b a.s ⊆ i.endSet := by
    rw [h.endEq]
    exact union_subset (inc.trans (filter_subset _ _)) (filter_subset _ _)
  obtain ⟨w,c⟩ := shapeExists inc rfl
  unfold Itinerary.inDraw
  dsimp only
  rw [h.fresh small,h.surv small]
  refine ⟨T.card,mem_range.mpr (by omega),T,mem_powersetCard.mpr ⟨inc,rfl⟩,
    sub,w,c.mem,?_,h.fit small inc c ?_ p⟩
  · intro d _
    have u := guardTiles (w:=fun j => w.2 j.val) g (fun j => c.2.1 j j.property) d
    simp only [pullGuard,zt,zh,c.1]
    exact u
  intro j m
  have off := c.2.2.2.1 j m
  exact reframeEq le_rfl (by decide) (v.contacts j (mem_filter.mp m).1) v.bits
    (c.2.1 j (mem_union_right _ m)) off.1 off.2

#print axioms restrictDraw
#print axioms Closed.inDraw
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
