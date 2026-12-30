import Uniform2752NoncePhysical
import Uniform2752NonceTransfer
import NonceCoverage2752

/-! The deletion address is exactly a covered quarter packet. Only the
first deleted read needs the cache-miss premise. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open ShrincsGolf
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.ReaderService
open Uniform2752.Reader.PM
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
namespace Physical
variable {sz : Sizes} {V K : Type}

theorem tupleGate (d : Data sz V) (p : P) (z : Zeros p) (j : Nonces p) :
    gateAt d.gates (ringQuery (packets p z j)) = some ⟨0,packets p z j⟩ :=
  d.all_five p (siteIndex p j.1) j.1.isLt j.2 (z j.1).1 (z j.1).2

open Channel _root_.Alias29.TableRun Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary Windows RateAudit Counter92 Channel.Live

inductive FirstAsk (p : P) (released event : Prop) : Prop where
  | seen {sz : Sizes} {K V : Type} {n : ℕ}
      (G : ReaderGateP sz K V) (shape : G.Q.isQ = isQuarter)
      (apart : FamDisj G.fams) (Δ : Deep sz K) (x : K × Coord → Label)
      (t : Raw sz Bool) (d : Tp n) (i : ℕ)
      (z : Zeros p) (j : Nonces p) (k : BitVec 256 → Raw sz Bool)
      (es : History sz) (rel : K × Coord → Bool)
      (run : Run ((schema Δ).service d) t x i =
        ((Raw.ask (ringQuery (packets p z j)) k,es),rel))
      (fresh : cached (ringQuery (packets p z j)) es = none)
      (missing : ¬ released → G.zavail es (G.Q.zeros (packets p z j)).1 = false)
      (genuine : (packets p z j).x = G.Q.Z (G.Q.zeros (packets p z j)).1)
      (lift : InputEvent Δ x t d (OtherEvent G.fams Δ x t d) i → event)

theorem FirstAsk.fires {p : P} {released event : Prop}
    (a : FirstAsk p released event) (off : ¬ released) : event := by
  cases a with
  | seen G shape apart Δ x t d i z j k es rel run fresh missing genuine lift =>
    exact lift (first_read G shape apart Δ x t d i _ (valid_packet p z j)
      k es rel run fresh (missing off) genuine)

end Physical
namespace Population.Nonce
variable {A M : Type}

/-- The model may count arbitrary later repeated asks. The first one
already contradicts the clear witness. -/
theorem gateCoverage (d : RealData M A) (place : M → P)
    (trace : ∀ p i, i < d.stop p → d.deleted p i → d.externalAsk p i)
    (first : ∀ p i, i < d.stop p → d.deleted p i → d.externalAsk p i →
      (∀ j < i, ¬ d.deleted p j) → Physical.FirstAsk (place p) (d.released p i) (d.input p i))
    (grant : ∀ p i, i < d.stop p → ¬ d.released p i)
    (clear : ∀ p i, i < d.stop p → ¬ d.input p i) :
    ∀ p i, i < d.stop p → d.deleted p i → d.externalAsk p i → ¬ d.released p i → d.input p i := by
  intro p i hi del _ _
  have ex : ∃ j, d.deleted p j := ⟨i,del⟩
  have lt := lt_of_le_of_lt (Nat.find_min' ex del) hi
  have h := Nat.find_spec ex
  have a := first p _ lt h (trace p _ lt h) (fun _ e => Nat.find_min ex e)
  exact (clear p _ lt (a.fires (grant p _ lt))).elim

#print axioms Physical.tupleGate
#print axioms Physical.FirstAsk.fires
#print axioms gateCoverage
end Population.Nonce
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
