import Uniform2754ChainRadiusProofJointSplit22
import Alias29ContactsPairRankLiteEq
import Uniform2754ChainRadiusProofJointWeighted22
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Paired.Duty
open _root_.RadiusMini.Fee
set_option maxRecDepth 32000
set_option maxHeartbeats 6000000

theorem feeAt22 (k e : ℕ) (v : Bool) :
    unitCoeff 16 7 k (amounts k e) ∅ v {0} 8 = _root_.RadiusMini.Fee.one k e v := by
  have h0 : masksEquiv ∅ = fun _ => false := by funext i;simp [masksEquiv]
  have h1 : masksEquiv ({0} : Mask) = _root_.RadiusMini.Fee.pick := by
    funext i;simp [masksEquiv,_root_.RadiusMini.Fee.pick]
  simp only [unitCoeff,natCode,Paired.rankEvalEq,h0,h1,←Paired.RapidRank.sumLite]
  rfl

theorem factorAt22 (k e : ℕ) (hke : k+e ≤ 14) :
    factor22 k (amounts k e) = (_root_.RadiusMini.Fee.pair k e:ℚ)/(2*23120^15) := by
  have h : populationSize k (amounts k e) = 14 := by
    change k+e+(14-k-e)=14
    omega
  have d : commonUnit 7 k (amounts k e) = 23120^15 := by
    unfold commonUnit
    rw [h,show Paths.radix 7=1445 by decide]
    norm_num
  have lo : 8 ≤ populationSize k (amounts k e) := by rw [h]; decide
  rw [factor22,charged22,charged22,if_pos lo,if_pos lo,feeAt22,feeAt22,d,
    _root_.RadiusMini.Fee.pair,Nat.cast_add]
  ring

def raw22 (freq : Code → ℕ) : ℚ :=
  (readPrice 8 _root_.RadiusMini.R22Grid.weight freq _root_.RadiusMini.R22Grid.radix : ℚ) /
    ((2^320 : ℕ):ℚ)

theorem profileSlot22 {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (ok : Possible 22 0 w E L freq) (eb : mass freq (fun _ => 1) = 8)
    (ea : mass freq (fun c => c.2.2.2) = 0) (c t : ℕ) :
    tightQuote 22 16 0 freq false c {0} t 8 ≤ raw22 freq := by
  have hn : (Partial.due false 0 {0}).card = 0 := by decide +kernel
  have hnz : 0 ≤ raw22 freq := by unfold raw22;positivity
  unfold tightQuote
  dsimp only
  split
  · apply max_le hnz
    apply sup'_le
    intro j hj
    have eq : j=0 := by rw [mem_range,hn,Nat.zero_min] at hj;omega
    subst j
    rw [hn]
    exact profile22 ok eb ea
  exact hnz

variable {w : Window} {g : Fin 22 → Status} {p : Paired.Pick (Fin 22)}

theorem profilePanel22 [Fact _root_.Uniform2754.WarmReplay] (h : Tagged 7 g w) (hp : Paired.weight g 16 7 p ≠ 0)
    (eb : mass (pickFrequency 0 g p) (fun _ => 1) = 8)
    (ea : mass (pickFrequency 0 g p) (fun c => c.2.2.2) = 0) :
    terminalPanel 16 26 0 (netComputed guide 0 22 0) false false g p ≤
      billEnd 16 w.k (Paired.load p) 0 false false
       (updated (tightQuote 22 16 0 (pickFrequency 0 g p) false
          (Paired.load p false+Paired.load p true)) (raw22 (pickFrequency 0 g p))) := by
  apply radiusStackBound (i:=0) (by decide) h hp
  intro m hm
  have step : ∀ a s, tightQuote 22 16 0 (pickFrequency 0 g p) false
      (Paired.load p false+Paired.load p true) m a s ≤
        updated (tightQuote 22 16 0 (pickFrequency 0 g p) false
          (Paired.load p false+Paired.load p true)) (raw22 (pickFrequency 0 g p)) m a s := by
    intro a s
    unfold updated
    split
    · rename_i yes
      rcases yes with ⟨rfl,rfl⟩
      exact profileSlot22 (possible h hp 0) eb ea _ _
    exact le_rfl
  obtain ⟨nn,le⟩ := tightReceipt (i:=0) (p:=p) (d:=0) (incoming:=false)
    (first:=false) h.fit.ready m hm
  constructor
  · exact fun z s => (nn z s).trans (step z s)
  intro x l z y eq low
  exact (le x z y eq low).trans (step _ _)


theorem general22 [Fact _root_.Uniform2754.WarmReplay] {w : Window} {g : Fin 22 → Status} {p : Paired.Pick (Fin 22)}
    (h : Tagged 7 g w) (hp : Paired.weight g 16 7 p ≠ 0)
    (eb : mass (pickFrequency 0 g p) (fun _ => 1) = 8)
    (ea : mass (pickFrequency 0 g p) (fun c => c.2.2.2) = 0) :
    terminalPanel 16 26 0 (netComputed guide 0 22 0) false false g p ≤
      billEnd 16 w.k (Paired.load p) 0 false false
        (updated (tightQuote 22 16 0 (pickFrequency 0 g p) false
          (Paired.load p false+Paired.load p true)) 0) +
      (_root_.RadiusMini.Fee.pair w.k (Paired.load p false) : ℚ)/(2*23120^15) *
        (raw22 (pickFrequency 0 g p)) := by
  have sz := (possible h hp 0).count
  rw [eb] at sz
  have f : Paired.load p = amounts w.k (Paired.load p false) := by
    funext x
    cases x
    · rfl
    change Paired.load p true = 14-w.k-Paired.load p false
    omega
  have fac := factorAt22 w.k (Paired.load p false) (by omega)
  rw [←f] at fac
  have b := profilePanel22 h hp eb ea
  rw [splitBill22,fac] at b
  exact b
#print axioms general22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
