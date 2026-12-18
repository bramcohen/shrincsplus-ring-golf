import Uniform2754HighLoadCarrierBins
import Alias29WaveNumbers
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

/-! The `paid` side of the start-side carrier close, with the shape hypotheses of `paidBins`
sorted into derived ones and named external inputs. This file imports only `Bins` (plus the
wave numbers) and builds on the x86 host. `Uniform2754HighLoadCarrierClose.lean` combines it
with `fits_of_event'` and `encode_injOn` into `CarrierBridge.transfer`.

The hypotheses of `paidBins` (= those of `paidRolled`, with `accept` replaced by `BinBound`):

* `h : ∀ i, B i ≤ 44`: DERIVED. Every shape uses the same depth `B i = t`, the first deeper
  failure, and `t ≤ 26`.
* `h4 : s % 4 = 0`, `hs : s ≤ 36`: the date conditions of the instantiation (block-aligned
  offered start). They stay as conditions on `s`.
* `hq : n ≤ q`, `vr : Wave.valid q f`: EXTERNAL, bundled as `WaveCap n q f`. They fix the
  wave cap `(q,f)` that also enters `BinBound` (through `quota s q f d`). `waveCapOf` proves
  `∃ f, WaveCap n n f` for `28 ≤ n ≤ 73` from `Alias29WaveNumbers.valid28 … valid73`.
* `ok : ∀ i l, stable (S i l)`, `initial : ∀ i t l, ready (goal B t) s (S i l) (C i t l)`,
  `hot : ∀ i t l, (C i t l).hot = H i l`: EXTERNAL, bundled as `Accounts n s B S H C`. They are
  the start-of-block account set-up: the seed pools `S` and the account `C i t l`
  (`Coins.Account`, ChainRepairPhysicalAccount.lean:18) of each lane, with `ready`
  (ChainRepairPhysicalFlow.lean:52) = `∀ U ⊆ S, valid w s U c`. A hot lane needs
  `C = ordinary (center M)`, whose `valid` is `Sparse play blank U s M ∧
  ∀ x ∈ U, (play x).site s = w.site s`; a cold lane can take `ordinary fresh`. The rate
  `rateOf S C H s T` is priced in these accounts, so they are the input of the price, not a
  consequence of the carrier.
* `D` (the team domain) is free here: the bound holds for every `D`. The close takes
  `D i := univ`, which proves `dom` on the fits side.
* `g`, `M` and the bin tables `W` (which fix the step menus `L d := (binTable n (W d)).step d`)
  stay parameters; `BinBound` stays the open physical hypothesis. -/

namespace Coins.Account.CarrierClose
open Rolling Colors CarrierPaid CarrierRolled CarrierAccept CarrierSupply Wide.Repair.Hybrid

/-- **External (wave cap).** The census bound `n ≤ q` and the checked wave certificate. -/
structure WaveCap (n q f : ℕ) : Prop where
  hq : n ≤ q
  vr : Wave.valid q f

/-- **External (start accounts).** Rotation-stable seed pools, accounts that are `ready` for
every target tape at the offered start `s`, and hot flags equal to the shape's hot vector. -/
structure Accounts {J : Type} (n s B : ℕ) (S : J → Fin n → Finset Seed) (H : J → Fin n → Bool)
    (C : J → Tape → Fin n → Account) : Prop where
  ok : ∀ i l,stable (S i l)
  initial : ∀ i t l,ready (goal B t) s (S i l) (C i t l)
  hot : ∀ i t l,(C i t l).hot=H i l

/-- `paidBins` for one depth `B ≤ 26`, with `h` derived and the external inputs bundled. -/
theorem paidClose {n : ℕ} {J : Type} {s q f B : ℕ}
    (S : J → Fin n → Finset Seed) (D : J → Finset (Teams n)) (H : J → Fin n → Bool)
    (C : J → Tape → Fin n → Account)
    (hB : B ≤ 26) (h4 : s%4=0) (hs : s ≤ 36) (wave : WaveCap n q f)
    (acc : Accounts n s B S H C)
    (g : ℕ) (M : Policies) (W : ℕ → Census → CarrierAccept.Shape → ℚ)
    (bound : ∀ d∈datesFrom s,BinBound (n:=n) g q f d M (W d)) (i : J) :
    wholeMean (S i) (fun z => Contacts.Masks.ind (allEvent (D i) s B q f (datesFrom s) (H i) z)) ≤
      rateOf (S i) (C i) (H i) s (rolled fun d => (binTable n (W d)).step d) :=
  paidBins S D H C (fun _ => B) (fun _ => by omega) h4 hs wave.hq wave.vr acc.ok acc.initial
    acc.hot g M W bound i

/-- **`hq`, `vr` derived for `q := n`** on the high-load range `28 ≤ n ≤ 73`, from the checked
wave certificates `Wave.valid28 … Wave.valid73` (Alias29WaveNumbers.lean). -/
theorem waveCapOf {n : ℕ} (lo : 28 ≤ n) (hi : n ≤ 73) : ∃ f,WaveCap n n f := by
  interval_cases n
  · exact ⟨_,le_rfl,Wave.valid28⟩
  · exact ⟨_,le_rfl,Wave.valid29⟩
  · exact ⟨_,le_rfl,Wave.valid30⟩
  · exact ⟨_,le_rfl,Wave.valid31⟩
  · exact ⟨_,le_rfl,Wave.valid32⟩
  · exact ⟨_,le_rfl,Wave.valid33⟩
  · exact ⟨_,le_rfl,Wave.valid34⟩
  · exact ⟨_,le_rfl,Wave.valid35⟩
  · exact ⟨_,le_rfl,Wave.valid36⟩
  · exact ⟨_,le_rfl,Wave.valid37⟩
  · exact ⟨_,le_rfl,Wave.valid38⟩
  · exact ⟨_,le_rfl,Wave.valid39⟩
  · exact ⟨_,le_rfl,Wave.valid40⟩
  · exact ⟨_,le_rfl,Wave.valid41⟩
  · exact ⟨_,le_rfl,Wave.valid42⟩
  · exact ⟨_,le_rfl,Wave.valid43⟩
  · exact ⟨_,le_rfl,Wave.valid44⟩
  · exact ⟨_,le_rfl,Wave.valid45⟩
  · exact ⟨_,le_rfl,Wave.valid46⟩
  · exact ⟨_,le_rfl,Wave.valid47⟩
  · exact ⟨_,le_rfl,Wave.valid48⟩
  · exact ⟨_,le_rfl,Wave.valid49⟩
  · exact ⟨_,le_rfl,Wave.valid50⟩
  · exact ⟨_,le_rfl,Wave.valid51⟩
  · exact ⟨_,le_rfl,Wave.valid52⟩
  · exact ⟨_,le_rfl,Wave.valid53⟩
  · exact ⟨_,le_rfl,Wave.valid54⟩
  · exact ⟨_,le_rfl,Wave.valid55⟩
  · exact ⟨_,le_rfl,Wave.valid56⟩
  · exact ⟨_,le_rfl,Wave.valid57⟩
  · exact ⟨_,le_rfl,Wave.valid58⟩
  · exact ⟨_,le_rfl,Wave.valid59⟩
  · exact ⟨_,le_rfl,Wave.valid60⟩
  · exact ⟨_,le_rfl,Wave.valid61⟩
  · exact ⟨_,le_rfl,Wave.valid62⟩
  · exact ⟨_,le_rfl,Wave.valid63⟩
  · exact ⟨_,le_rfl,Wave.valid64⟩
  · exact ⟨_,le_rfl,Wave.valid65⟩
  · exact ⟨_,le_rfl,Wave.valid66⟩
  · exact ⟨_,le_rfl,Wave.valid67⟩
  · exact ⟨_,le_rfl,Wave.valid68⟩
  · exact ⟨_,le_rfl,Wave.valid69⟩
  · exact ⟨_,le_rfl,Wave.valid70⟩
  · exact ⟨_,le_rfl,Wave.valid71⟩
  · exact ⟨_,le_rfl,Wave.valid72⟩
  · exact ⟨_,le_rfl,Wave.valid73⟩

/-- A team domain of all teams: every pair `K ⊆ T` is a team. This is `dom` with `D i := univ`. -/
theorem domUniv {n : ℕ} {T K : Finset (Fin n)} (h : K ⊆ T) :
    ∃ e∈(univ : Finset (Teams n)),e.all=T ∧ e.live=K :=
  ⟨⟨(T,K),h⟩,mem_univ _,rfl,rfl⟩

#print axioms paidClose
#print axioms waveCapOf
#print axioms domUniv
end Coins.Account.CarrierClose
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
