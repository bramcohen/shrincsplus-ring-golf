import Uniform2754IncompletePrefixOutline
import Uniform2754ChainRepairGapPairs
import Uniform2754ChainRepairGapSplit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout

def returnCode (l : List Spot) (s : Finset Spot) : Uniform2754.HighSource.Pattern :=
  ⟨l,GapEdges.rekey (l.map (GapEdges.fromTile l s)),(l.toFinset \ s).card,
    ∑ z ∈ s, (10 - (GapEdges.fromTile l s z).1)⟩

theorem rekeyMap {X Y : Type} [DecidableEq X] [DecidableEq Y] {f : X → Y}
    (inj : Function.Injective f) (l : List X) :
    GapEdges.rekey (l.map f) = GapEdges.rekey l := by
  unfold GapEdges.rekey
  rw [←List.map_reverse,List.dedup_map_of_injective inj,←List.map_reverse,List.map_map]
  exact List.map_congr_left fun a _ => GapEdges.index inj _ a

theorem returnCodeEq {xs : OrbitLimits.Demand q} (ok : GapEdges.Regular xs) :
    Uniform2754.HighSource.code xs = returnCode (xs.map Cover.forget) (GapEdges.seen xs) := by
  have ord := GapEdges.keyLinks ok.nd
  rw [ok.roles] at ord
  have eq := rekeyMap (f:=Sum.inl (β:=Fin q)) (fun _ _ e => Sum.inl.inj e)
    ((xs.map Cover.forget).map (GapEdges.fromTile (xs.map Cover.forget) (GapEdges.seen xs)))
  rw [List.map_map] at eq
  have count := congrArg Finset.card ok.firsts
  rw [card_image_of_injOn ok.headInj] at count
  unfold Uniform2754.HighSource.code returnCode
  have key := ord.symm.trans eq
  rw [count,ok.bits,key]

#print axioms returnCodeEq
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
