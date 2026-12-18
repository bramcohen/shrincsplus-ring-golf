import Uniform2754HighLoadCarrierClose
import Uniform2754HighLoadCarrierTapeBridge
import Uniform2754HighLoadCarrierTapePaid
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

/-! The start-side carrier close with tape-indexed pools.  `fits_of_event''` is
`fits_of_event'` (Uniform2754HighLoadCarrierFitsKey.lean) targeting `entries'`
(Uniform2754HighLoadCarrierTapeBridge.lean): the encode round's seeds land in the pool at the
round's own tape `turnTape xt`.  `carrier_price'` is `carrier_price`
(Uniform2754HighLoadCarrierClose.lean) through `transfer'`, `fits_of_event''` and `paidClose'`
(Uniform2754HighLoadCarrierTapePaid.lean); the right side is the same `price`. -/

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent

/-- **`fits` with tape-indexed pools.**  `fits_of_event'`'s hypotheses (Uniform…FitsKey.lean)
with the seed pool `S i` read at the round's tape `turnTape xt`, concluding membership in
`entries'`. -/
theorem fits_of_event'' {J : Type} [Fintype J] {n s q f : ℕ} {k : Fin 3} {xt : Ticket}
    {b : Bucket n} {vs : Fin n → Role}
    (S : J → Tape → Fin n → Finset Seed) (D : J → Finset (Teams n)) (H : J → Fin n → Bool)
    (B : J → ℕ) (i : J) (cBase : ℕ)
    (h4 : s%4=0) (hs : s≤ 36) (hB : B i≤ s) (h26 : B i≤ 26)
    (cf : ∀ j,firstContact k (B i) xt (b j) (vs j)) (h : Event.regular k b xt)
    (hot : H i=fun j => live (play (seedsOf (B i) b vs j)) (goal (B i) (turnTape xt)) s)
    (dom : ∀ T,Plan.pinned36 k xt b T → ∃ e∈D i,e.all=T ∧
      e.live=central (play ∘ seedsOf (B i) b vs) (goal (B i) (turnTape xt)) 36 T)
    (pool : ∀ j,seedsOf (B i) b vs j∈S i (turnTape xt) j) (hcn : cBase< n) :
    (⟨i,(roundOf (B i) b xt vs,cBase+n*ownerCode (b,xt))⟩ : Σ _ : J,Round n × ℕ) ∈
      Forest.Physical.CarrierBridge.entries' S
        (fun i z => allEvent (D i) s (B i) q f (datesFrom s) (H i) z) (fun _ => n*64^(n+1)) := by
  have ev : allEvent (D i) s (B i) q f (datesFrom s) (H i) (roundOf (B i) b xt vs) := by
    rw [hot]
    exact allEvent_of_event (D i) h4 hs hB h26 cf h dom
      (CarrierKey.key_of (play ∘ seedsOf (B i) b vs) (goal (B i) (turnTape xt)) (by omega)
        (fun j => lane_copies (cf j).1 (exposes_turn (cf j).1.2.2 (cf j).1.1.2.1)
          (fc_land (cf j) h26) (by omega))
        (goal_copies (r := (turnTape xt,fun i => turnTape (b i))) k
          (exposes_turn (readBitsOk xt (B i) (46-(B i))).2
            (by rw [(readBitsOk xt (B i) (46-(B i))).1];omega)) (by omega) (by omega)))
  unfold Forest.Physical.CarrierBridge.entries' Forest.Physical.CarrierBridge.possible'
  simp only [Finset.mem_sigma,Finset.mem_product,Finset.mem_filter,Finset.mem_univ,
    Finset.mem_range,Fintype.mem_piFinset,true_and]
  refine ⟨⟨pool,ev⟩,?_⟩
  have hd : ownerCode (b,xt)+1≤ 64^(n+1) := ownerCode_lt (b,xt)
  have hmul := Nat.mul_le_mul (le_refl n) hd
  have hexp : n*(ownerCode (b,xt)+1)=n*ownerCode (b,xt)+n := by ring
  omega

#print axioms fits_of_event''
end Coins.Account.CarrierEncode

namespace Coins.Account.CarrierClose
open Rolling Colors CarrierTapePaid

/-- **The start-side carrier price with tape-indexed pools.**  `carrier_price` through
`transfer'`, `fits_of_event''` and `paidClose'`; the right side is the same `price`. -/
theorem carrier_price' {n j s q f : ℕ} (k : Fin 3) (m : Fin 9)
    (hn : 0 < n) (h4 : s%4=0) (hs : s ≤ 36) (hB : j ≤ s) (h26 : j ≤ 26)
    (wave : WaveCap n q f)
    (S : (Fin n → Bool) → Tape → Fin n → Finset Seed)
    (C : (Fin n → Bool) → Tape → Fin n → Account)
    (acc : Accounts' n s j S (fun i => i) C)
    (pool : ∀ z∈Forest.Physical.CarrierBridge.wins k n j m,∀ vs : Fin n → Role,
      (∀ l,firstContact k j z.2 (z.1 l) (vs l)) →
      ∀ l,CarrierEncode.seedsOf j z.1 vs l∈S (hotOf j s z.1 z.2 vs) (CarrierEvent.turnTape z.2) l)
    (g : ℕ) (M : Policies) (W : ℕ → Rolling.Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈CarrierPaid.datesFrom s,CarrierSupply.BinBound (n:=n) g q f d M (W d)) :
    Forest.Physical.tested k n j (by omega) m
      (Forest.Physical.CarrierBridge.price k n n (fun _ => n*64^(n+1))
        (fun i => CarrierTapePaid.rateOf' (S i) (C i) i s
          (CarrierRolled.rolled fun d => (CarrierSupply.binTable n (W d)).step d))) :=
  have h35 : j ≤ 35 := by omega
  Forest.Physical.CarrierBridge.transfer' k n j (by omega) m S
    (fun i z => allEvent univ s j q f (CarrierPaid.datesFrom s) i z) (fun _ => n*64^(n+1))
    (fun i => CarrierTapePaid.rateOf' (S i) (C i) i s
      (CarrierRolled.rolled fun d => (CarrierSupply.binTable n (W d)).step d))
    (fun z => ⟨hotOf j s z.1 z.2 (rolesOf k h35 z.1 z.2),
      (CarrierEncode.roundOf j z.1 z.2 (rolesOf k h35 z.1 z.2),0+n*CarrierEncode.ownerCode z)⟩)
    (fun z hz => CarrierEncode.fits_of_event'' S (fun _ => univ) (fun i => i) (fun _ => j)
      (hotOf j s z.1 z.2 (rolesOf k h35 z.1 z.2)) 0 h4 hs hB h26
      (rolesOf_first k h35 z.1 z.2) (wins_regular hz) rfl
      (fun _ _ => domUniv (Finset.filter_subset _ _))
      (pool z hz _ (rolesOf_first k h35 z.1 z.2)) hn)
    (CarrierEncode.encode_injOn (fun z => hotOf j s z.1 z.2 (rolesOf k h35 z.1 z.2))
      (fun _ => 0) (rolesOf k h35) (fun _ _ => hn))
    (fun i => paidClose' S (fun _ => univ) (fun i => i) C h26 h4 hs wave acc g M W bound i)

#print axioms carrier_price'
end Coins.Account.CarrierClose
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
