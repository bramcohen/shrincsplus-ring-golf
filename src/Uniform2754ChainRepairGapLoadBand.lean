import Uniform2754ChainRepairGapPairsReceipt
import Uniform2754ChainRepairGapLoadProfile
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


namespace Forest
open Paired.Forest.Single
structure Tier where
  recent : ℕ
  high : ℕ
  mid : ℕ
deriving DecidableEq

def Tier.ok (n : ℕ) (s : Tier) := s.recent ≤ n ∧ s.high ≤ 3 ∧ s.mid ≤ 1 ∧ s.high+s.mid ≤ s.recent

def grouping (n c : ℕ) (w : Summary) (r : ℕ) : Tier :=
  let recent := min n (r+w.pop 1+w.pop 2+(if c<2 then w.pop 3 else 0))
  let high := min recent (min 1 r + w.badges 1+w.badges 2)
  ⟨recent,high,min (recent-high) (if c=0 then w.badges 3 else 0)⟩

def forecast (n : ℕ) (k : Fin 3) (j : ℕ) (s : Tier) (h : ℕ) :=
  2*Envelope.coeff n (Envelope.rates s.high s.mid s.recent) h*
    (degreeScale k.val (j+1)/2048)^h

theorem identify (k : Fin 3) (b c : ℕ) (g : Fin n → Paired.Status) (r : ℕ) :
    partFee k g b c r = forecast n k (4*b+c) (grouping n c (summary b g) r) := rfl

theorem attainable {b : ℕ} {g : Fin n → Paired.Status} (h : Paired.Restrict b g)
    (c r : ℕ) : Tier.ok n (grouping n c (summary b g) r) := by
  have f := oneStar h 1 (by decide)
  have y := oneStar h 2 (by decide)
  have z := oneStar h 3 (by decide)
  simp only [Tier.ok,grouping,summary]
  split_ifs <;> omega
#print axioms attainable
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

