import Alias29ColumnNormalize
import Alias29ColumnFixed
import Alias29ColumnProfile
namespace Alias29.Shortage.Replay
open ShrincsGolfCandidate.Match (Shp exl)
open ShrincsGolfCandidate.Match.Shp (Inp Orc)
open Short2755.Primary.RootGame.Alias29.External Short2755.Primary.RootGame.Alias29.Column
open Alias29.Images.FieldTree.Sr Alias29.Images.FieldTree.Sr.Signer
open ShrincsGolf OracleSpec OracleComp
open scoped Classical
noncomputable section
set_option maxHeartbeats 760000
set_option maxRecDepth 8500
set_option exponentiation.threshold 10000

def subject (t : Tr) (ok : branch t = true) (k i : Nat) (o : Orc Node Ans (shp t)) :
    Warm (shp t) o := by
  cases t with
  | tip => contradiction
  | join b n l r => exact lowerSeries b n l r k i o

theorem presented (h : Hash) (c : Ctx) (t : Tr) (ok : branch t = true) (k i : Nat) :
    Feeds (pull h c k i t) (nodeValues h c k i t (subject t ok k i (orcT h c t k i).1))
      [] (St.init t) := by
  cases t with
  | tip => contradiction
  | join b n l r => exact lowerFeed b n l r k i h c

variable (h : Hash) (c : Ctx) (n : Nat) (tl tr : Tr) (k : Nat)
    (okL : branch tl = true) (okR : branch tr = true)
    (sp : Spacious (shp tl)) (z : Sites → Ans)
    (o : Orc Node Ans (shp tl)) (g : Inp Node (shp tl) → Ans)
    (t : Orc Node Ans (shp tr) × (Inp Node (shp tr) → Ans))

theorem atLists (eq : ((o,g),t) = (orcT h c (.join 19 n tl tr) k 0).1)
    (read : ∀ j ∈ exl merkleNodeOf rsd (shp tl) o, g j = z ((slots sp o).index j)) :
    (evalWithAnswerFn h (searchM c (.join 19 n tl tr) k)).map (Prod.map VT.val VT.val) =
      (Top.choose (planFor sp (subject tl okL (k-1) 0 o) t (subject tr okR (k-1) 1 t.1)
        (tl.cap+tr.cap)) (vis z)).map (restore z) := by
  change ((o,g),t) = (orcT h c tl (k-1) 0,orcT h c tr (k-1) 1) at eq
  have eo := congrArg (fun v => v.1.1) eq
  have eg := congrArg (fun v => v.1.2) eq
  have et := congrArg Prod.snd eq
  dsimp only at eo eg et
  subst o g t
  exact normalized h c n tl tr k sp z _ _ read (presented h c tl okL _ _) (presented h c tr okR _ _)
#print axioms atLists
end
end Alias29.Shortage.Replay
