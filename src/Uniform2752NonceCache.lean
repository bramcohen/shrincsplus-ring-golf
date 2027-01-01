import Uniform2752NonceGate
import Uniform2752PlayerResidual

/-! Cache lookup before a first public read. See NonceRun2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open ShrincsGolf
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open Uniform2754.Compiler.Tape.ReaderService
open Uniform2752.Reader.PM
open Channel _root_.Alias29.TableRun Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary Windows RateAudit Counter92 Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 18000
namespace Physical
variable {sz : Sizes} {K : Type} (s : Service sz (K × Coord)) (t : Raw sz Bool)
    (x : K × Coord → Label)

theorem firstUncached (q : Query) (i : ℕ) (prior : ∀ j < i, ∀ es, ¬ Ask s t x j q es) :
    cached q (Run s t x i).1.2 = none := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have old := ih (fun j hj => prior j (Nat.lt_succ_of_lt hj))
    change cached q ((s.machine t).step x (Run s t x i)).1.2 = none
    rcases e : Run s t x i with ⟨⟨raw,es⟩,rel⟩
    rw [e] at old
    cases raw with
    | done a => exact old
    | sign m k => exact old
    | ask r k =>
      have ne : r ≠ q := by
        rintro rfl
        exact prior i (Nat.lt_succ_self i) es ⟨k,rel,e⟩
      change cached q (.read r _ :: es) = none
      rw [cached,if_neg ne]
      exact old

def deletedAt (p : P) (z : Zeros p) (i : ℕ) : Prop :=
  ∃ j es, Ask s t x i (ringQuery (packets p z j)) es

theorem tupleUncached {p : P} {z : Zeros p} {i : ℕ}
    (prior : ∀ j < i, ¬ deletedAt s t x p z j) (j : Nonces p) :
    cached (ringQuery (packets p z j)) (Run s t x i).1.2 = none :=
  firstUncached s t x _ i (fun u hu es ask => prior u hu ⟨j,es,ask⟩)

#print axioms firstUncached
#print axioms tupleUncached
end Physical
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
