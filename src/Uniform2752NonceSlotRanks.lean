import Uniform2752NonceRankFill

/-! Extract a rank injection at every cache slot including empty slots. See NonceCount2752.md. -/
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

open Installed.Supplier (Cache VariableSlot)
open Physical (Slot)

variable {p : P} {q : Hash} {H : Ring → Word} {v : Tuple p} {zeros : Zeros p}

def FilledSlots (q : Hash) (zeros : Zeros p) (c : Cache) :=
  ∀ s : Slot, s.p = widen (packed p) → VariableSlot s →
    c.labels s = [] ∨ ∃ (o : Owner p) (t : Fin 6) (d : Fin 8)
      (live : Finset (Rank p t)) (fill : Rank p t → Fill),
      c.labels s = fillValues live fill q d ∧
        ∀ i ∈ live, AtRank q zeros o t i (fill i)

theorem slotRanks (table : ∀ u, q (ringQuery u) = H u)
    (actual : ∀ j, v j = H (packets p zeros j))
    {c : Cache} (slots : FilledSlots q zeros c) :
    Extracts c p (labels p H v) := by
  intro s hp hv
  rcases slots s hp hv with empty | ⟨o,t,d,live,fill,eq,sites⟩
  · let o : Owner p := ⟨0,by rw [ownerCount]; rcases owner_cases p with e|e|e <;> omega⟩
    rw [empty]
    exact ⟨o,0,0,⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩,fun i => Fin.elim0 i⟩
  · rw [eq]
    obtain ⟨index,he⟩ := atRankList table actual o t d live fill sites
    exact ⟨o,t,d,index,he⟩

#print axioms slotRanks

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
