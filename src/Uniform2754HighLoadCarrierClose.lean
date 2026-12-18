import Uniform2754HighLoadCarrierFitsKey
import Uniform2754HighLoadCarrierClosePaid
/-
  The start-side carrier close: `CarrierBridge.transfer` for the D1 high-load start side,
  from `BinBound` and the named external inputs.

  Instantiation (Uniform2753CarrierBridge.lean:57-64):
    p := n,  J := Fin n → Bool (a shape is its hot vector),  H i := i,
    B i := j (the first deeper failure, `j ≤ 26`),  D i := univ,  cBase := 0,
    copies i := n·64^(n+1),  P i := allEvent univ s j q f (datesFrom s) i,
    rate i := rateOf (S i) (C i) i s (rolled fun d => (binTable n (W d)).step d),
    encode z := ⟨hot vector of z, (roundOf j z.1 z.2 vs, 0 + n·ownerCode z)⟩ with the
    first-contact roles `vs := rolesOf` (`fc_exists`, `j ≤ 35`).

  Hypotheses of `fits_of_event'`:
    `h4`, `hs`, `hB : j ≤ s`, `h26 : j ≤ 26`: date conditions, kept on `(j, s)`.
    `cf`: PROVED (`rolesOf_first`, from `fc_exists`).
    `h : Event.regular`: PROVED (`wins_regular`: `wins` ⊆ `completeClass` ⊆ `whole` ⊆ `deepAt`).
    `hot`: PROVED by `rfl`, since the shape index is the hot vector of the win.
    `dom`: PROVED with `D i := univ` (`domUniv`, `central ⊆ T` by `filter_subset`).
    `hcn`: PROVED from `0 < n` with `cBase := 0`.
    `pool`: EXTERNAL, the seed pools must contain the encode seeds.
  `one`: PROVED (`encode_injOn`).
  `paid`: `paidClose` (Uniform2754HighLoadCarrierClosePaid.lean) from `WaveCap`, `Accounts`
    and `BinBound`.

  BUILD.  Fits imports Uniform2753CarrierBridge, whose closure (ChainRepairRow) does not fit
  this x86 host; this file is mock-checked (hlfits/MockClose.lean, bodies byte-identical,
  `python hlfits/bodies.py <this> hlfits/MockClose.lean`).
-/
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

namespace Coins.Account.CarrierClose

/-- First-contact roles for the lanes of a win (they exist for `B ≤ 35`, `fc_exists`). -/
def rolesOf {n : ℕ} (k : Fin 3) {B : ℕ} (h35 : B ≤ 35) (b : Bucket n) (x : Ticket) : Fin n → Role :=
  fun l => (CarrierFirst.fc_exists (k:=k) (r:=x) (y:=b l) h35).choose

theorem rolesOf_first {n : ℕ} (k : Fin 3) {B : ℕ} (h35 : B ≤ 35) (b : Bucket n) (x : Ticket) :
    ∀ l,firstContact k B x (b l) (rolesOf k h35 b x l) :=
  fun l => (CarrierFirst.fc_exists (k:=k) (r:=x) (y:=b l) h35).choose_spec

/-- The hot vector of an encode round at the offered start `s`. -/
def hotOf {n : ℕ} (B s : ℕ) (b : Bucket n) (x : Ticket) (vs : Fin n → Role) : Fin n → Bool :=
  fun l => live (play (CarrierEncode.seedsOf B b vs l)) (goal B (CarrierEvent.turnTape x)) s

/-- A win is a regular event: `wins` filters `completeClass`, which implies `whole`, then
`deepAt`, whose first conjunct is `Event.regular`. -/
theorem wins_regular {k : Fin 3} {n j : ℕ} {m : Fin 9} {z : Bucket n × Ticket}
    (hz : z∈Forest.Physical.CarrierBridge.wins k n j m) : Event.regular k z.1 z.2 :=
  (Finset.mem_filter.mp hz).2.1.1.1

/-- **The start-side carrier price.**  `CarrierBridge.transfer` at the first deeper failure
`j ≤ 26` with the offered start `s`, from `BinBound` and the external inputs `WaveCap`,
`Accounts` and `pool`. -/
theorem carrier_price {n j s q f : ℕ} (k : Fin 3) (m : Fin 9)
    (hn : 0 < n) (h4 : s%4=0) (hs : s ≤ 36) (hB : j ≤ s) (h26 : j ≤ 26)
    (wave : WaveCap n q f)
    (S : (Fin n → Bool) → Fin n → Finset Seed) (C : (Fin n → Bool) → Tape → Fin n → Account)
    (acc : Accounts n s j S (fun i => i) C)
    (pool : ∀ z∈Forest.Physical.CarrierBridge.wins k n j m,∀ vs : Fin n → Role,
      (∀ l,firstContact k j z.2 (z.1 l) (vs l)) →
      ∀ l,CarrierEncode.seedsOf j z.1 vs l∈S (hotOf j s z.1 z.2 vs) l)
    (g : ℕ) (M : Policies) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈CarrierPaid.datesFrom s,CarrierSupply.BinBound (n:=n) g q f d M (W d)) :
    Forest.Physical.tested k n j (by omega) m
      (Forest.Physical.CarrierBridge.price k n n (fun _ => n*64^(n+1))
        (fun i => CarrierPaid.rateOf (S i) (C i) i s
          (CarrierRolled.rolled fun d => (CarrierSupply.binTable n (W d)).step d))) :=
  have h35 : j ≤ 35 := by omega
  Forest.Physical.CarrierBridge.transfer k n j (by omega) m S
    (fun i z => allEvent univ s j q f (CarrierPaid.datesFrom s) i z) (fun _ => n*64^(n+1))
    (fun i => CarrierPaid.rateOf (S i) (C i) i s
      (CarrierRolled.rolled fun d => (CarrierSupply.binTable n (W d)).step d))
    (fun z => ⟨hotOf j s z.1 z.2 (rolesOf k h35 z.1 z.2),
      (CarrierEncode.roundOf j z.1 z.2 (rolesOf k h35 z.1 z.2),0+n*CarrierEncode.ownerCode z)⟩)
    (fun z hz => CarrierEncode.fits_of_event' S (fun _ => univ) (fun i => i) (fun _ => j)
      (hotOf j s z.1 z.2 (rolesOf k h35 z.1 z.2)) 0 h4 hs hB h26
      (rolesOf_first k h35 z.1 z.2) (wins_regular hz) rfl
      (fun _ _ => domUniv (Finset.filter_subset _ _))
      (pool z hz _ (rolesOf_first k h35 z.1 z.2)) hn)
    (CarrierEncode.encode_injOn (fun z => hotOf j s z.1 z.2 (rolesOf k h35 z.1 z.2))
      (fun _ => 0) (rolesOf k h35) (fun _ _ => hn))
    (fun i => paidClose S (fun _ => univ) (fun i => i) C h26 h4 hs wave acc g M W bound i)

#print axioms rolesOf_first
#print axioms wins_regular
#print axioms carrier_price
end Coins.Account.CarrierClose
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
