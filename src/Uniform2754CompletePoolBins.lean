import Uniform2754CompletePoint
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

/-- A single density gives both the center and the first-activation
price. Unused lanes keep the exact cardinality after intersecting with
the indicated live flag. -/
def poolRate (B s : ℕ) (d : Tape → Fin n → ℚ) (S : Tape → Fin n → Finset Seed)
    (H : Fin n → Bool) (L : ℕ → Rolling.Step) :=
  densityRate d (fun t l => Density.poolAt B s (S t l) t (H l))
    (fun t l => siteAccount B s (d t l * 2^46) (H l)) H s L

theorem poolBins (h4 : s%4=0) (hs : s ≤ 36) (hB : B ≤ s) (h26 : B ≤ 26) (hj : j < s)
    (P : Occurrence) (S : J → Tape → Fin n → Finset Seed)
    (H : J → Fin n → Bool) (O : J → Finset (PrefixCode n))
    (suf : ∀ b x, P k n b x → HighSource.suffix k n x j b)
    (cover : ∀ b x, P k n b x → ∀ vs, (∀ i, firstContact k B x (b i) (vs i)) →
      ∃ a, frontFits B s (S a) (H a) (O a) (b,x) vs)
    (d : J → Tape → Fin n → ℚ)
    (ok : ∀ i t l, Coins.stable (S i t l))
    (inv : ∀ i (b : Bonus n) t, S i (Coins.shift b t) = S i t)
    (den : ∀ i t l, Density.bounded s (S i t l) (d i t l))
    (wave : WaveCap n q f)
    (g : ℕ) (M : Policies) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈datesFrom s, CarrierSupply.BinBound (n:=n) g q f d M (W d)) :
    occurrenceCost P k n ≤ Load.unitCap k *
      ((∑ i, poolRate B s (d i) (S i) (H i) (fun b => (binTable n (W b)).step b) *
        Fintype.card Tape * (O i).card) / Fintype.card Ticket) / Fintype.card (Bucket n) := by
  have a : Density.Profile s S (fun i t l => d i t l * 2^46) :=
    ⟨ok,inv,fun i t l => (den i t l).point hs⟩
  refine frontBins h4 hs hB h26 hj P _ H O suf ?_ _ (a.accounts hs h26 H) d ?_ wave g M W bound
  · intro b x p vs cf
    obtain ⟨i,r,e,m⟩ := cover b x p vs cf
    refine ⟨i,r,e,fun l => mem_inter.mpr ⟨m l,mem_sitePool.mpr ?_⟩⟩
    exact (congrFun e l).symm
  intro i t
  have e : (fun l => d i t l * 2^46 / 2^46) = d i t := by
    funext l
    exact mul_div_cancel_right₀ _ (by positivity)
  have lim := a.limits hs B H i t
  rw [e] at lim
  exact lim

#print axioms poolBins
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
