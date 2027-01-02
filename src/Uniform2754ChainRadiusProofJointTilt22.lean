import Uniform2754ChainRadiusProofJointNeck22Sum
import Uniform2754ChainRadiusProofJointSplit22
import Alias29ContactsPairRankLiteEq
import Alias29ContactsPairSignedCode
import Uniform2754ChainRadiusProofJointUniversal22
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
section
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

def updated (F : Stack) (v : ℚ) : Stack := fun m a s =>
  if m=({0} : Mask) ∧ s=8 then v else F m a s

theorem slot22 {w : Window} {E L : ℕ} {freq : Code → ℕ}
    (ok : Possible 22 0 w E L freq) (eb : mass freq (fun _ => 1) = 8)
    (ea : mass freq (fun c => c.2.2.2) = 0) (c t : ℕ) :
    tightQuote 22 16 0 freq false c {0} t 8 ≤ (37876278258560773 : ℚ)/10^25 := by
  have hn : (Partial.due false 0 {0}).card = 0 := by decide +kernel
  unfold tightQuote
  dsimp only
  split
  · apply max_le (by positivity)
    apply sup'_le
    intro j hj
    have eq : j=0 := by rw [mem_range,hn,Nat.zero_min] at hj;omega
    subst j
    rw [hn]
    exact universal22 ok eb ea
  positivity

variable {w : Window} {g : Fin 22 → Status} {p : Paired.Pick (Fin 22)}

theorem panel22 (h : Tagged 7 g w) (hp : Paired.weight g 16 7 p ≠ 0)
    (eb : mass (pickFrequency 0 g p) (fun _ => 1) = 8)
    (ea : mass (pickFrequency 0 g p) (fun c => c.2.2.2) = 0) :
    terminalPanel 16 26 0 (netComputed guide 0 22 0) false false g p ≤
      billEnd 16 w.k (Paired.load p) 0 false false
       (updated (tightQuote 22 16 0 (pickFrequency 0 g p) false
          (Paired.load p false+Paired.load p true)) ((37876278258560773:ℚ)/10^25)) := by
  apply radiusStackBound (i:=0) (by decide) h hp
  intro m hm
  have step : ∀ a s, tightQuote 22 16 0 (pickFrequency 0 g p) false
      (Paired.load p false+Paired.load p true) m a s ≤
        updated (tightQuote 22 16 0 (pickFrequency 0 g p) false
          (Paired.load p false+Paired.load p true)) ((37876278258560773:ℚ)/10^25) m a s := by
    intro a s
    unfold updated
    split
    · rename_i yes
      rcases yes with ⟨rfl,rfl⟩
      exact slot22 (possible h hp 0) eb ea _ _
    exact le_rfl
  obtain ⟨nn,le⟩ := tightReceipt (i:=0) (p:=p) (d:=0) (incoming:=false)
    (first:=false) h.fit.ready m hm
  constructor
  · exact fun z s => (nn z s).trans (step z s)
  intro x l z y eq low
  exact (le x z y eq low).trans (step _ _)
#print axioms panel22
end Joint
namespace Joint
open Paired.Duty
set_option maxHeartbeats 5000000

def charged22 (k : ℕ) (n : Bool → ℕ) (v : Bool) :=
  if 8 ≤ populationSize k n then
    (unitCoeff 16 7 k n ∅ v {0} 8 : ℚ) / commonUnit 7 k n
  else 0

theorem part22 (k : ℕ) (n : Bool → ℕ) (v : Bool) (F : Stack) (z : ℚ) (a : ℕ) :
    Paired.ticketPrice 16 7 k n ∅ v {0} (updated F z {0} a) =
    Paired.ticketPrice 16 7 k n ∅ v {0} (updated F 0 {0} a) + charged22 k n v * z := by
  rw [Paired.unitEq,Paired.unitEq]
  let N := populationSize k n
  let r (s : ℕ) := (unitCoeff 16 7 k n ∅ v {0} s : ℚ)
  have eq (s : ℕ) : r s * updated F z {0} a s =
      r s * updated F 0 {0} a s + if s=8 then r 8*z else 0 := by
    by_cases h : s=8 <;> simp [updated,h]
  change (∑ s ∈ range (N+1),r s * updated F z {0} a s)/_ =
    (∑ s ∈ range (N+1),r s * updated F 0 {0} a s)/_ + _
  simp only [eq,sum_add_distrib,sum_ite_eq',mem_range,Nat.lt_succ_iff,add_div]
  unfold charged22 r N
  split <;> ring

def factor22 (k : ℕ) (n : Bool → ℕ) :=
  (charged22 k n true+charged22 k n false)/2

theorem splitBill22 (k : ℕ) (n : Bool → ℕ) (F : Stack) (z : ℚ) :
    billEnd 16 k n 0 false false (updated F z) =
    billEnd 16 k n 0 false false (updated F 0) + factor22 k n * z := by
  have m : ({0} : Mask) ∈ Paired.Duty.selected 0 false false := by decide +kernel
  have due0 : Partial.due false 0 {0} = ∅ := by decide +kernel
  unfold billEnd
  rw [← add_sum_erase _ _ m,← add_sum_erase _ (fun m =>
    endTicket 16 k n (Partial.due false 0 m) m (updated F 0 m)) m]
  have other (w : Mask) (hw : w ∈ (Paired.Duty.selected 0 false false).erase {0}) :
      updated F z w = updated F 0 w := by
    funext a s
    simp [updated,(mem_erase.mp hw).1]
  have rest := sum_congr (s₁:=(Paired.Duty.selected 0 false false).erase {0}) rfl
    (fun w hw => congrArg (endTicket 16 k n (Partial.due false 0 w) w) (other w hw))
  rw [rest,due0]
  simp only [endTicket,Paired.resolve,Finset.not_nonempty_empty,if_false,part22 k n _ F z]
  unfold factor22
  ring

#print axioms splitBill22
end Joint
end LatePair
end Duty
end

section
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

theorem profilePanel22 (h : Tagged 7 g w) (hp : Paired.weight g 16 7 p ≠ 0)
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


theorem general22 {w : Window} {g : Fin 22 → Status} {p : Paired.Pick (Fin 22)}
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

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair
namespace Joint
open Paired.Duty MenuDP

def slotPosition (m : Mask) : Fin 8 :=
  ⟨(if (1:Fin 4) ∈ m then 1 else 0) + (if (2:Fin 4) ∈ m then 2 else 0) +
    (if (3:Fin 4) ∈ m then 4 else 0),by split_ifs <;> decide⟩

def multiplier (m : Mask) := WarmMini.Neck22.scale (slotPosition m)

theorem placeSlot : ∀ m : Mask, earlySlots m 0 [0,1,2,3] =
    WarmMini.Neck22.positions (slotPosition m) := by decide +kernel

theorem noDue22 : ∀ m : Mask, Partial.due false 0 m = ∅ := by decide +kernel

theorem eligible22 : ∀ m : Mask, m ∈ Paired.Duty.selected 0 false false →
    m ∈ Bands.first 0 := by decide +kernel

def replace22 (F : Stack) (x : ℚ) : Stack := fun m t s =>
  if s=8 then multiplier m * x else F m t s

def scaledCharge22 (k : ℕ) (n : Bool → ℕ) (v : Bool) (m : Mask) :=
  if 8 ≤ populationSize k n then
    (unitCoeff 16 7 k n ∅ v m 8 : ℚ) * multiplier m / commonUnit 7 k n
  else 0

theorem scaledPart22 (k : ℕ) (n : Bool → ℕ) (v : Bool) (m : Mask) (F : Stack) (z : ℚ) (a : ℕ) :
    Paired.ticketPrice 16 7 k n ∅ v m (replace22 F z m a) =
    Paired.ticketPrice 16 7 k n ∅ v m (replace22 F 0 m a) + scaledCharge22 k n v m * z := by
  rw [Paired.unitEq,Paired.unitEq]
  let N := populationSize k n
  let r (s : ℕ) := (unitCoeff 16 7 k n ∅ v m s : ℚ)
  have eq (s : ℕ) : r s * replace22 F z m a s =
      r s * replace22 F 0 m a s + if s=8 then r 8*(multiplier m*z) else 0 := by
    by_cases h : s=8 <;> simp [replace22,h]
  change (∑ s ∈ range (N+1),r s * replace22 F z m a s)/_ =
    (∑ s ∈ range (N+1),r s * replace22 F 0 m a s)/_ + _
  simp only [eq,sum_add_distrib,sum_ite_eq',mem_range,Nat.lt_succ_iff,add_div]
  unfold scaledCharge22 r N
  split <;> ring

def scaledFactor22 (k : ℕ) (n : Bool → ℕ) :=
  ∑ m ∈ Paired.Duty.selected 0 false false,
    (scaledCharge22 k n true m + scaledCharge22 k n false m)/2

theorem splitScaled22 (k : ℕ) (n : Bool → ℕ) (F : Stack) (z : ℚ) :
    billEnd 16 k n 0 false false (replace22 F z) =
    billEnd 16 k n 0 false false (replace22 F 0) + scaledFactor22 k n * z := by
  unfold billEnd scaledFactor22
  rw [sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun m _ => ?_
  rw [noDue22]
  simp only [endTicket,Paired.resolve,Finset.not_nonempty_empty,if_false,scaledPart22 k n _ m F z]
  ring

def markedPrice22 (k : ℕ) (n : Bool → ℕ) (v : Bool) :=
  ∑ m ∈ Paired.Duty.selected 0 false false, unitCoeff 16 7 k n ∅ v m 8 * multiplier m

theorem exactScaled22 (k : ℕ) (n : Bool → ℕ) (h : populationSize k n = 14) :
    scaledFactor22 k n =
      ((markedPrice22 k n true : ℚ)+markedPrice22 k n false)/(2*23120^15) := by
  have d : commonUnit 7 k n = 23120^15 := by
    unfold commonUnit
    rw [h,show Paths.radix 7=1445 by decide]
    norm_num
  have lo : 8 ≤ populationSize k n := by rw [h]; decide
  unfold scaledFactor22 markedPrice22
  simp only [scaledCharge22,if_pos lo,d,Nat.cast_sum,Nat.cast_mul,←sum_div,sum_add_distrib]
  ring
#print axioms exactScaled22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
