import Uniform2754ChainWarmProofTraceAgeLink
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Token (large)
open Machine (State)
open Limit (totals limitedPrice)

def keys (q cap : ℕ) : Finset Key :=
  (range (min q cap+1)).biUnion fun l =>
  (range (q-l+1)).biUnion fun i =>
  (range (q-l-i+1)).biUnion fun g =>
  (range (min i 1+1)).biUnion fun F =>
  (range (min g 1+1)).image fun G => (⟨l,0,0,i,g,F,G⟩ : Key)

theorem keyMem (q cap : ℕ) (b : Key) : b ∈ keys q cap ↔ Sized q cap b := by
  simp only [keys,mem_biUnion,mem_image,mem_range]
  constructor
  · rintro ⟨l,hl,i,hi,g,hg,F,hF,G,hG,rfl⟩
    constructor
    · simp [bucket]
    all_goals dsimp only;omega
  intro h
  obtain ⟨a,c,d,e,f⟩ := h
  have eq : (⟨b.live,0,0,b.one,b.two,b.markOne,b.markTwo⟩ : Key)=b := by
    rcases b with ⟨l,n,t,i,j,F,G⟩
    simp only [bucket,Key.mk.injEq] at a
    obtain ⟨_,rfl,rfl,_⟩ := a
    rfl
  exact ⟨b.live,by omega,b.one,by omega,b.two,by omega,b.markOne,by omega,b.markTwo,by omega,eq⟩

def values (R : WarmCore.Intake.Bank) (b : Key) := R b.live b.one b.two b.markOne b.markTwo

theorem advanceBound {q u cap k p d : ℕ} (hd : 0 < d)
    (hq : q ≤ 28) (hh : denom u (index p) + numer u (index p) ≤ 4096)
    (ha : 0 < denom u (index p)) (S : State) (valid : S.valid q)
    (W : Marked → ℕ) (hw : ∀ s ∈ S.retained,S.fineWeight s ≤ W s)
    (old total : ℕ → ℕ) (ho : ∀ j ≤ q,S.fallbackWeight j ≤ old j)
    (ht : ∀ j ≤ q,totals S.retained S.fineWeight j ≤ total j)
    (fit : ∀ y,young y=y → Sound y q → cover u q p W y 1 < large)
    (D A B : WarmCore.Cube) (R : WarmCore.Intake.Bank) (K : PolicyRow)
    (fits : ∀ l ≤ min q cap,Fits (D l) (A l) (B l) l)
    (ok : ∀ l ≤ min q cap,∀ i ≤ q-l,∀ g ≤ q-l-i,∀ F ≤ min i 1,∀ G ≤ min g 1,
      WarmCore.Intake.row
        (WarmCore.Intake.cells (occ W) q (denom u (index p)) (numer u (index p)))
        A B R l i g F G = true) :
    let r := values R
    let V := Fallback.fromBook D
    let T := Limit.advance cap V (2^500) u q k p d K S
    (∀ s ∈ T.retained,T.fineWeight s ≤ Paid K p r s) ∧
    ∀ j,T.fallbackWeight j ≤ lost K p (emitted (keys q cap)) issue (readRate r) j +
      up (projected q k (charges V) old j) (2^500) 1 +
      up (projected q k (limitedPrice cap V) total j) (2^500) 1 := by
  intro r V T
  refine step (cap:=cap) (k:=k) hd hq hh S valid W hw old total ho ht fit _ rfl D A B r K
    (keys q cap) (fun _ _ h _ => (keyMem _ _ _).mpr h) ?_ ?_
  · intro b h
    have a := (keyMem _ _ _).mp h
    have c := a.total
    have e := a.active
    exact fits _ (by omega)
  intro b h
  have a := (keyMem _ _ _).mp h
  have c := a.total
  have e := a.active
  apply checkEntry q cap b a W u p d hd ha A B r
  exact ok b.live (by omega) b.one (by omega) b.two (by omega) b.markOne a.one b.markTwo a.two

#print axioms advanceBound
