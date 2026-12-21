import Uniform2754IncompleteSideFlagOffer
import Uniform2754IncompleteSideKey
import Uniform2754IncompleteSideKeyMono
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout.Backward
open _root_.Uniform2754.SideEval

/-- A replay at a fixed price, reusable at lower heights and count caps. -/
structure Tariff (m L h c : ℕ) where
  price : ℕ
  bits : ℕ
  amount : ℕ
  offer : ∀ {n q H d : ℕ}, m ≤ n → H ≤ h → d ≤ c → (L:ℤ)*size H ≤ 2048 →
    ∃ a : _root_.Uniform2754.IncompleteRows.Primary, StartChoice n q L H d a ∧
      ∀ M, a.mass M q d ≤ (amount:ℚ≥0) / (2^bits)^2 *
        premium M q d ((price:ℚ≥0)/1000)

namespace Tariff
variable {m L h c : ℕ}

def scalar (a : Key m L h c) : Tariff m L h c where
  price := a.price
  bits := a.bits
  amount := a.amount
  offer := by
    intro n q H d age ht cap _
    let b := a.restrict ht age cap
    refine ⟨b.primary,keyChoice b q,fun M => ?_⟩
    simp only [Primary.mass,Key.primary,zero_mul,sum_const_zero,add_zero]
    exact le_rfl

def mixed {s : Wide.Four.Spec} {v : ℕ} (e : s.Evidence v) :
    Tariff s.age s.L s.h s.cap where
  price := s.p
  bits := 76
  amount := v
  offer := by
    intro n q H d age ht cap width
    rw [← pow_mul, show 76*2 = 152 by rfl]
    exact FlagWeights.offer e age ht cap width

def bill (a : Tariff m L h c) (M : ℕ → ℚ≥0) (q d : ℕ) : ℚ≥0 :=
  (a.amount:ℚ≥0) / (2^a.bits)^2 * premium M q d ((a.price:ℚ≥0)/1000)

#print axioms scalar
#print axioms mixed
end Tariff
end Stem.Layout.Backward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
