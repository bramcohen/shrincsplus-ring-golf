import Uniform2754CompleteFullPrice
import Uniform2754CompleteWave
import Uniform2754CompleteInvoice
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical

/-- Integer degree ceilings before any prefix factors or factorials. -/
def DegreeCap (G : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n s i : ℕ, 5 ≤ n → n ≤ 28 → 4 ≤ s → s ≤ 36 → s%4 = 0 → i ≤ n →
    fullPrice n (n+1) (Wave.Complete.packed (n+1)) (2^512) (2^576) (2^256) s i ≤ G n s i

structure PrefixRows (n j : ℕ) (k : Fin 3) (m : Fin 8) (J : Type) where
  s : ℕ
  B : ℕ
  lo : 4 ≤ s
  h4 : s%4 = 0
  hs : s ≤ 36
  hB : B ≤ s
  h26 : B ≤ 26
  hj : j < s
  S : J → Tape → Fin n → Finset Seed
  O : J → Finset (PrefixCode n)
  cover : ∀ b x, Sizes.group j m k n b x → ∀ vs, (∀ i, firstContact k B x (b i) (vs i)) →
    ∃ a, (∀ u, (owners (b,x),front s (drawOf (b,x)) u) ∈ O a) ∧
      ∀ i, seedsOf B b vs i ∈ S a (turnTape x) i
  d : J → Tape → Fin n → ℚ
  ok : ∀ i t l, Coins.stable (S i t l)
  inv : ∀ i (b : Bonus n) t, S i (Coins.shift b t) = S i t
  den : ∀ i t l, Density.bounded s (S i t l) (d i t l)
  r : J → Fin n → ℚ × ℚ
  rate : ∀ i t l, ((Density.poolAt B s (S i t l) t false).card : ℚ) ≤ (r i l).1 * 2^46 ∧
    d i t l ≤ (r i l).2

variable {m : Fin 8} (R : PrefixRows n j k m J)

def PrefixRows.price (G : ℕ → ℕ → ℕ → ℕ) : ℚ :=
  Load.unitCap k * ∑ a, codeMass (R.O a) *
    Signed.mix (List.ofFn (R.r a)) (fun i => (G n R.s i : ℚ) / (↑(2^512 : ℕ) : ℚ)) 0

theorem PrefixRows.bound {G : ℕ → ℕ → ℕ → ℕ} (cap : DegreeCap G)
    (low : 5 ≤ n) (high : n ≤ 28) (inside : Ordinary2754.interior j) :
    occurrenceCost (Sizes.group j m) k n ≤ R.price G := by
  have wave : WaveCap n (n+1) (Wave.Complete.packed (n+1)) :=
    ⟨by omega, Wave.Complete.checked (by omega) (by omega)⟩
  have suf : ∀ b x, Sizes.group j m k n b x → HighSource.suffix k n x j b := by
    intro b x he
    obtain ⟨_,h,_,_,_⟩ := Sizes.selected inside he
    exact ⟨fun t _ ht => h.1.1.1.1 t ht, h.1.1.1.2⟩
  refine (fullRows (Q:=2^512) (U:=2^576) (V:=2^256) R.lo R.h4 R.hs R.hB R.h26 R.hj
    (Sizes.group j m) R.S R.O suf R.cover R.d R.ok R.inv R.den wave
    (by positivity) (by positivity) (by positivity) R.r R.rate).trans ?_
  unfold price
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (by unfold codeMass; positivity)
  apply Signed.mixLe
  · intro v hv
    obtain ⟨l,rfl⟩ := List.mem_ofFn.mp hv
    let t : Tape := fun _ => false
    refine ⟨nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans (R.rate a t l).1)
      (by positivity), ?_⟩
    exact le_trans (nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans
      (R.den a t l (siteAt 0,fun _ => false))) (by positivity)) (R.rate a t l).2
  · intro i _ hi
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact Nat.cast_le.mpr (cap n R.s i low high R.lo R.hs R.h4 (by simpa using hi))

#print axioms PrefixRows.bound
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
