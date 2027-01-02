import Uniform2752NonceSlotRanks
import ReaderPhysicalBlock2752
import Uniform2752NonceOffered

/-! Extract the ordered ranks from the supplier block at an actual returned offer. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

open _root_.Alias29.U2752.Signer.MenuChain (Triple unpack absorb)
open _root_.Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Cache (Fill)
open _root_.Alias29.Images.FieldTree (or57')

namespace Block
variable {p : P} {q : Hash} {H : Ring → Word} {v : Tuple p} {zeros : Zeros p}
    (blocks : ∀ p, Block p) (u : Requests q blocks)

def PhysicalRanks (q : Hash) (zeros : Zeros p) (b : Block p) :=
  ∀ o t, ∀ i ∈ b.live o t, AtRank q zeros o t i (b.fill o t i)

theorem slots (data : PhysicalRanks q zeros (blocks p)) :
    FilledSlots q zeros (cache q blocks u) := by
  intro s hp _
  rcases labels_at q blocks u s hp with empty | ⟨o,t,d,eq⟩
  · exact .inl empty
  · exact .inr ⟨o,t,d,(blocks p).live o t,(blocks p).fill o t,eq,data o t⟩

theorem rankEvidence (table : ∀ r, q (ringQuery r) = H r)
    (actual : ∀ j, v j = H (packets p zeros j))
    {sk : SecretKey} (success : Offered sk q p → (blocks p).success)
    (data : (blocks p).success → PhysicalRanks q zeros (blocks p))
    (offer : Offered sk q p) :
    (cache q blocks u).success p ∧ Extracts (cache q blocks u) p (labels p H v) :=
  ⟨success offer,slotRanks table actual (slots blocks u (data (success offer)))⟩

#print axioms slots
#print axioms rankEvidence
end Block

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
