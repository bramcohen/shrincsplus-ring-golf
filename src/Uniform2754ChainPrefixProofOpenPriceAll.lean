import Uniform2754ChainPrefixProofOpenBoundary
import Uniform2754ChainPrefixProofOpenTileGroup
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


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



open GapEdges

variable {j : ℕ}

def captures (k : Fin 3) (n j : ℕ) (g : ℤ) (L : Finset Boundary) :=
  ∀ (x : Ticket) (b : Bucket n) (y : ℤ) (xs ys : Demand n),
    Split (firstFrame k x j) (Event.tapes k b) (j+1) y g xs ys →
    xs.length+ys.length ≤ n+2 → Regular (xs++ys) →
    GapEdges.legal ((xs++ys).map forget) (GapEdges.seen (xs++ys)) → Boundary.read y xs ys ∈ L

theorem priceAll {I : Type} (s : Finset I) (v : I → LateCount.Full.Population k n j x)
    (P : Bucket n → Prop) (l : 32 ≤ j) (hi : j < 34) {g : ℤ} (small : g ≤ 28)
    {L : Finset Boundary} (ok : captures k n j g L)
    (cover : ∀ b, P b → ∃ a ∈ s, history (v a).H b) :
    probability (fun b => P b ∧ unfinished k n j g b x) ≤
      ∑ u ∈ L, ∑ a ∈ s, classCost (v a) g (u.form n) := by
  let B := fun (u : Boundary) (a : I) (b : Bucket n) => ∃ xs ys : Demand n,
        fixedGap (v a) u.y g xs ys b ∧ xs.length=u.count ∧ Regular (xs++ys) ∧
          code (xs++ys)=u.form n
  refine bucketUnion _ L (fun u b => ∃ a ∈ s, B u a b) _ ?_ ?_
  · rintro b ⟨p,y,xs,ys,e,m,r⟩
    obtain ⟨a,h,t⟩ := cover b p
    exact ⟨_,ok x b y xs ys e m r r.matching,a,h,xs,ys,⟨t,e⟩,rfl,r,readForm y r⟩
  intro u _
  exact bucketUnion _ s (B u) _ (fun _ h => h) (fun a _ =>
    groupPrice (v a) l hi (y:=u.y) small (u.form n) u.count (B u a) (fun _ h => h))
#print axioms priceAll
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
