import Uniform2754ChainPrefixProofOpenFixed
import Uniform2754ChainPrefixProofOpenPrice
import Uniform2754ChainRepairGapPairs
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

open LateCount.Full
variable {j : ℕ}

abbrev Signature := List Tile × Finset Tile

def admissible (j n : ℕ) (k : Fin 3) (g : ℕ) (L : Finset Signature) :=
  ∀ (x : Ticket) (b : Bucket n) (y : ℤ) (xs ys : Demand n),
    Split (firstFrame k x j) (Event.tapes k b) (j+1) y g xs ys →
    (xs++ys).length ≤ n+2 → Regular (xs++ys) → legal ((xs++ys).map forget) (seen (xs++ys)) →
    (((xs++ys).map forget),seen (xs++ys)) ∈ L

def order (u : Signature) := (u.1.toFinset \ u.2).card

theorem groupedOpen {I : Type} (s : Finset I) (v : I → LateCount.Full.Population k n j x)
    (P : Bucket n → Prop) (last : j < 34) (g : ℕ) {L : Finset Signature}
    (ok : admissible j n k g L) (cover : ∀ b, P b → ∃ a ∈ s, history (v a).H b) :
    probability (fun b => P b ∧ unfinished k n j g b x) ≤
      ∑ u ∈ L, ∑ a ∈ s, (v a).price (order u) := by
  refine bucketUnion _ L (fun u b => P b ∧ ∃ z, segment k x j b g u.1 u.2 z)
    _ ?_ ?_
  · rintro b ⟨p,y,xs,ys,e,m,r⟩
    exact ⟨_,ok x b y xs ys e (by simpa using m) r r.matching,
      p,xs++ys,rfl,rfl,r,y,xs,ys,e,rfl⟩
  intro u _
  refine bucketUnion _ s (fun a b => history (v a).H b ∧ ∃ z, segment k x j b g u.1 u.2 z)
    _ ?_ (fun a _ => singlePattern (v a) last g u.1 u.2)
  rintro b ⟨p,m⟩
  obtain ⟨a,h,t⟩ := cover b p
  exact ⟨a,h,t,m⟩
#print axioms groupedOpen
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
