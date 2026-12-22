import Uniform2754OrderedRouteCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.SlotPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ}


open Colors CarrierFinite

open Rolling CarrierAccept
variable {s r : ℕ} {a : Fin 4}
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

variable {R A D : Finset (Fin n)} {k b l h j fuel : ℕ} {P : Policy}

abbrev Piece := Hybrid.Sketch × List Group × ℕ

def direct (s : ℕ) (a : Fin 4) (P : Policy) (r q g u : ℕ) : Finset Piece :=
  if 0<g ∧ ¬(Hybrid.feasible q s a 1 g ∧ Hybrid.stop P 1 r g=some 0) then
    (splits (stampVisit s a 0) 1).image fun v => (none,[v],u+1)
  else ∅

def joinPiece (e : PathEnd) (y : Tail) : Piece :=
  (some (e.1.length,e.2.1,e.2.2.1,e.2.2.2.1,y.1),e.1++y.2.1,y.2.2)

def pieces (s : ℕ) (a : Fin 4) (P : Policy) (r q g u : ℕ) : Finset Piece :=
  direct s a P r q g u ∪
    (paths s q a P (Wide.Repair.cut s a+r+1) 1 r g u).biUnion fun e =>
    (tails s a e.2.1 e.2.2.2.1 e.2.2.1 e.2.2.2.2).image (joinPiece e)

theorem sortedLen (s : ℕ) (a : Fin 4) (j r : ℕ) (ys : List (Finset (Fin n))) :
    (sortedStamps s a j r ys).length = ys.length := by
  induction ys generalizing j r with
  | nil => rfl
  | cons U ys ih => simp only [sortedStamps,List.length_cons,ih]

theorem pieceMem (R : Finset (Fin n)) {x : Hybrid.Record (Fin n)}
    (ok : x.fits P r q s a A g) (legal : x.allowed P r q s a g) :
    (sketch x,(x.stamps s r a).map (summarizeStamp R),(x.output A).card) ∈
      pieces s a P r q g A.card := by
  cases x with
  | direct i =>
    have mv := splitMem R (stampVisit s a 0) {i}
    rw [card_singleton] at mv
    apply mem_union_left
    rw [direct,if_pos ⟨ok.1,legal⟩,Hybrid.Record.output,card_insert_of_notMem ok.2]
    exact mem_image_of_mem _ mv
  | ordered ys b h l D xs =>
    apply mem_union_right
    refine mem_biUnion.mpr ⟨_,pathMem R ok.1 (by omega),mem_image.mpr ⟨_,tailMem R ok.2,?_⟩⟩
    simp only [joinPiece,List.length_map,sortedLen,sketch,Hybrid.Record.stamps,
      Hybrid.Record.output,List.map_append]
#print axioms pieceMem
end Coins.Account.SlotPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
