import Uniform2754ChainRepairGapPhysical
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


namespace GapEdges
variable {xs : Demand n}
def tag (xs : Demand n) (a : Fin n) : Tile ⊕ Fin n :=
  if a∈owners xs then Sum.inl (forget (heads xs a)) else Sum.inr a

theorem tagInj (d : (xs.map forget).Nodup) : Function.Injective (tag xs) := by
  intro a b e
  unfold tag at e
  split_ifs at e with m h g <;> simp at e
  · have p := headSpec a m
    have q := headSpec b h
    have r := List.inj_on_of_nodup_map d p.1 q.1 e
    exact p.2.1.symm.trans ((congrArg Mark.key r).trans q.2.1)
  exact e

def rekey {X : Type} [DecidableEq X] (l : List X) :=
  l.map (fun z => l.reverse.dedup.reverse.idxOf z)

theorem index {X Y : Type} [DecidableEq X] [DecidableEq Y] {f : X → Y}
    (h : Function.Injective f) (l : List X) (z : X) :
    (l.map f).idxOf (f z)=l.idxOf z := by
  induction l with
  | nil => simp
  | cons a l ih =>
    by_cases u : a=z
    · subst a;simp
    have m := mt (@h a z) u
    simp [List.idxOf_cons,u,m,Ne.symm u,Ne.symm m,ih]

theorem keyLinks (d : (xs.map forget).Nodup) :
    rekey ((xs.map Mark.key).map (tag xs))=links xs := by
  have h := tagInj d
  unfold rekey links
  rw [←List.map_reverse,List.dedup_map_of_injective h,←List.map_reverse,List.map_map]
  exact List.map_congr_left (fun a _ => index h _ a)
#print axioms keyLinks
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

