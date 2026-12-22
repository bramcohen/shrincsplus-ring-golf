import Uniform2754CompletePoolRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

def rowRate (B s : ℕ) (d : Tape → Fin n → ℚ) (S : Tape → Fin n → Finset Seed)
    (L : ℕ → Rolling.Step) :=
  avg (fun t => ∑ a ∈ states n, startProduct B s (d t) (S t) t a * rescale (rolled L) s a)

/-- The prefix cover need only recover the old ranks, owners, and
admissible seed pools. The live flags are read from the encoded round. -/
theorem rowBins (h4 : s%4=0) (hs : s ≤ 36) (hB : B ≤ s) (h26 : B ≤ 26) (hj : j < s)
    (P : Occurrence) (S : J → Tape → Fin n → Finset Seed)
    (O : J → Finset (PrefixCode n))
    (suf : ∀ b x, P k n b x → HighSource.suffix k n x j b)
    (cover : ∀ b x, P k n b x → ∀ vs, (∀ i, firstContact k B x (b i) (vs i)) →
      ∃ a, (∀ u, (owners (b,x),front s (drawOf (b,x)) u) ∈ O a) ∧
        ∀ i, seedsOf B b vs i ∈ S a (turnTape x) i)
    (d : J → Tape → Fin n → ℚ)
    (ok : ∀ i t l, Coins.stable (S i t l))
    (inv : ∀ i (b : Bonus n) t, S i (Coins.shift b t) = S i t)
    (den : ∀ i t l, Density.bounded s (S i t l) (d i t l))
    (wave : WaveCap n q f)
    (g : ℕ) (M : Policies) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈datesFrom s, CarrierSupply.BinBound (n:=n) g q f d M (W d)) :
    occurrenceCost P k n ≤ Load.unitCap k *
      ((∑ i, rowRate B s (d i) (S i) (fun b => (binTable n (W b)).step b) *
        Fintype.card Tape * (O i).card) / Fintype.card Ticket) / Fintype.card (Bucket n) := by
  refine (poolBins h4 hs hB h26 hj P (fun i : J × (Fin n → Bool) => S i.1)
    Prod.snd (fun i => O i.1) suf ?_ (fun i => d i.1) (fun i => ok i.1) (fun i => inv i.1)
    (fun i => den i.1) wave g M W bound).trans_eq ?_
  · intro b x p vs cf
    obtain ⟨i,o,m⟩ := cover b x p vs cf
    exact ⟨(i,fun l => live (play (seedsOf B b vs l)) (goal B (turnTape x)) s),o,rfl,m⟩
  rw [Fintype.sum_prod_type]
  simp only [←sum_mul,sumPool,rowRate]

#print axioms rowBins
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
