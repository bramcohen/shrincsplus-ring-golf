import Alias29ColumnReads
namespace Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr
open Alias29.Shortage (Warm)
open ShrincsGolfCandidate.Match (exl)
attribute [local irreducible] merkleNodeOf
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 6500
variable (h : Hash) (c : Ctx) (b n : Nat) (l r : Tr) (k i : Nat)

def seedHalf (l r : Tr) : Half := ⟨St.init l,St.init r,[],[],[]⟩
def series : Warm (shp (.join b n l r)) (orcT h c (.join b n l r) k i).1 :=
  Warm.requested _ _ (requests h c b l r k i n (seedHalf l r))
def nodeValues (t : Tr) (w : Warm (shp t) (orcT h c t k i).1) :=
  w.inputs.map (fun j => Alias29.Shortage.merkleNodeOf ((orcT h c t k i).2 j))

theorem seriesFeed :
    Feeds (pull h c k i (.join b n l r))
      (nodeValues h c k i (.join b n l r) (series h c b n l r k i)) [] (St.init (.join b n l r)) := by
  have a := reads h c b n l r k i n (seedHalf l r) [] rfl ⟨0,inv_init h c _ _ _⟩
  unfold jv at a
  rw [sameNode] at a
  exact a
#print axioms seriesFeed
end
end Alias29.Images.FieldTree.Sr.Signer
