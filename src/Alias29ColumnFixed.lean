import Alias29ColumnCongr
namespace Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr
open Alias29.Shortage (Warm Ans)
open ShrincsGolfCandidate.Match.Shp (Orc)
open scoped Classical
noncomputable section
set_option maxHeartbeats 700000
set_option maxRecDepth 7000
variable (b n : Nat) (l r : Tr) (k i : Nat)
theorem sameRequests {h h' : Hash} {c c' : Ctx}
    (same : (orcT h c (.join b n l r) k i).1 = (orcT h' c' (.join b n l r) k i).1) :
    requests h c b l r k i = requests h' c' b l r k i := by
  have ll : orcT h c l (k-1) (2*i) = orcT h' c' l (k-1) (2*i) := congrArg Prod.fst same
  have rr : orcT h c r (k-1) (2*i+1) = orcT h' c' r (k-1) (2*i+1) := congrArg Prod.snd same
  have e := fill_same (next_same _ _ _ ll) (next_same _ _ _ rr) b (l.cap+r.cap)
  have eq : found h c b l r k i = found h' c' b l r k i := funext e
  unfold requests
  apply congrArg fetch
  funext s
  unfold pick
  rw [eq]

def witness (o : Orc Node Ans (shp (.join b n l r))) (xs : List Pair) : Prop :=
  ∃ p : Hash × Ctx, (orcT p.1 p.2 (.join b n l r) k i).1 = o ∧
    requests p.1 p.2 b l r k i n (seedHalf l r) = xs
def lowerSeries (o : Orc Node Ans (shp (.join b n l r))) : Warm _ o :=
  Warm.requested _ o (Classical.epsilon (witness b n l r k i o))
theorem lowerFeed (h : Hash) (c : Ctx) :
    Feeds (pull h c k i (.join b n l r)) (nodeValues h c k i (.join b n l r)
      (lowerSeries b n l r k i (orcT h c (.join b n l r) k i).1)) [] (St.init (.join b n l r)) := by
  let o := (orcT h c (.join b n l r) k i).1
  have ex : ∃ xs, witness b n l r k i o xs := ⟨_,(h,c),rfl,rfl⟩
  obtain ⟨p,hp,eq⟩ := Classical.epsilon_spec ex
  have he : Classical.epsilon (witness b n l r k i o) = requests h c b l r k i n (seedHalf l r) :=
    eq.symm.trans (congrFun (congrFun (sameRequests b n l r k i hp) n) _)
  exact Eq.mpr (congrArg (fun ys : List Pair =>
    Feeds (pull h c k i (.join b n l r)) (nodeValues h c k i (.join b n l r)
      (Warm.requested _ o ys)) [] (St.init (.join b n l r))) he) (seriesFeed h c b n l r k i)
#print axioms lowerFeed
end
end Alias29.Images.FieldTree.Sr.Signer
