import Uniform2754ChainPrefixProofOpenCode
import Uniform2754ChainPrefixProofOpenPopulation
import Uniform2754ChainLateProofEarlier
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
def segment (k : Fin 3) (x : Ticket) (j : ℕ) (b : Bucket n) (g : ℤ)
    (l : List Tile) (s : Finset Tile) (u : Demand n) :=
  u.map forget = l ∧ seen u = s ∧ Regular u ∧
    ∃ y xs ys, Split (firstFrame k x j) (Event.tapes k b) (j+1) y g xs ys ∧ u = xs++ys

theorem singlePattern (v : LateCount.Full.Population k n j x) (last : j < 34)
    (g : ℤ) (l : List Tile) (s : Finset Tile) :
    probability (fun b => history v.H b ∧ ∃ u, segment k x j b g l s u) ≤
      v.price (l.toFinset \ s).card := by
  let D := l.toFinset \ s
  let B := fun (T : Finset (Fin n)) (σ : Equiv.Perm (Fin D.card)) (b : Bucket n) =>
    history v.H b ∧ ∃ u, segment k x j b g l s u ∧ taggedFirsts u D T σ
  apply orderedUnion _ _ _ _ _ B
  · rintro b ⟨hb,u,m⟩
    obtain ⟨e,σ,w⟩ := encodeFirsts m.2.2.1 D (by rw [m.1,m.2.1])
    exact ⟨_,e,σ,hb,u,m,w⟩
  intro T hT σ
  by_cases t : ∃ b, B T σ b
  · obtain ⟨b,hb,u,⟨p,q,r,y,xs,ys,a,rfl⟩,w⟩ := t
    have bound := v.sideUpper last hb a (xs++ys) (fun _ h => h)
    rw [w.1] at bound
    refine le_trans ?_ bound
    apply probMono
    rintro c ⟨hc,z,⟨p',q',r',y',xs',ys',a',rfl⟩,w'⟩
    rw [sameFirsts r r' (p.trans p'.symm) (q.trans q'.symm) w w']
    exact ⟨hc, fun _ m => (sideMarker a' m).2.2⟩
  have zero : probability (B T σ) = 0 := by simp [probability,avg,Masks.ind,not_exists.mp t]
  rw [zero]
  exact mul_nonneg (mul_nonneg (probNN _) (by norm_num)) (prod_nonneg fun a _ => v.rateNN a)
#print axioms singlePattern
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
