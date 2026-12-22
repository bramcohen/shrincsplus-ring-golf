import Uniform2754ChainRadiusProofJointBias22Proof
import Uniform2754ChainRadiusProofJointAllStays22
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
open _root_.RadiusMini.Bias Paired.Duty

def bucket22 (k e : ℕ) (v : Bool) (s : ℕ) :=
  let Z := atPower k e v 1 + 1
  _root_.Alias29.Radix.unpack Z (atPower k e v Z) s

theorem bucket22_eq (k e : ℕ) (v : Bool) (h : populationSize k (amounts k e) = 14)
    (s : ℕ) (hs : s ≤ 14) :
    (∑ m ∈ Paired.Duty.selected 0 false false,
      unitCoeff 16 7 k (amounts k e) ∅ v m s * multiplier m) = bucket22 k e v s := by
  have hi : s < populationSize k (amounts k e) + 1 := by rw [h];omega
  let Z := atPower k e v 1 + 1
  change _ = _root_.Alias29.Radix.unpack Z (atPower k e v Z) s
  have bound : (∑ x,scalePack22 k e v x) < Z := by
    unfold Z
    rw [packBias22]
    simp [_root_.Alias29.Radix.pack]
  rw [packBias22,_root_.Alias29.Radix.recover _ _ _ _ (Paired.indexBound _ _ _ _ _) bound s hi]
  simp only [Paired.recoverWhole _ _ _ _ _ _ _ _ hi,_root_.Alias29.Radix.atDegree,scalePack22,sum_mul]
  rw [sum_comm]

def dot22 (k e : ℕ) (v : Bool) (W : ℕ → ℕ → ℕ) (freq : Code → ℕ) :=
  (∑ s ∈ range 15, (bucket22 k e v s:ℚ) * (rawAt22 W freq s/1000000)) / 23120^15

theorem sumTicket22 (k e : ℕ) (v : Bool) (W : ℕ → ℕ → ℕ) (freq : Code → ℕ)
    (h : populationSize k (amounts k e) = 14) (t : ℕ) :
    (∑ m ∈ Paired.Duty.selected 0 false false,
      Paired.ticketPrice 16 7 k (amounts k e) ∅ v m (allAt22 W freq m t)) =
        dot22 k e v W freq := by
  have d : commonUnit 7 k (amounts k e) = 23120^15 := by
    unfold commonUnit
    rw [h,show Paths.radix 7=1445 by decide]
    norm_num
  simp only [Paired.unitEq,h,d,←sum_div,dot22]
  rw [sum_comm]
  refine congrArg (fun x : ℚ => x / 23120^15) (sum_congr rfl fun s hs => ?_)
  have hle : s ≤ 14 := Nat.le_of_lt_succ (mem_range.mp hs)
  rw [←bucket22_eq _ _ _ h _ hle,Nat.cast_sum,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [allAt22,if_pos hle,Nat.cast_mul,mul_assoc]

theorem billSum22 (k e : ℕ) (W : ℕ → ℕ → ℕ) (freq : Code → ℕ)
    (h : populationSize k (amounts k e) = 14) :
    billEnd 16 k (amounts k e) 0 false false (allAt22 W freq) =
      (dot22 k e true W freq + dot22 k e false W freq) / 2 := by
  simp only [billEnd,noDue22,endTicket,Paired.resolve,Finset.not_nonempty_empty,if_false,
    sum_add_distrib,←sum_div,sum_sub_distrib,sumTicket22 k e _ W freq h]
  ring

theorem weightedStay22 [Fact _root_.Uniform2754.WarmReplay] {w : Window} {g : Fin 22 → Status} {p : Paired.Pick (Fin 22)}
    (h : Tagged 7 g w) (hp : Paired.weight g 16 7 p ≠ 0)
    (eb : mass (pickFrequency 0 g p) (fun _ => 1) = 8)
    (ea : mass (pickFrequency 0 g p) (fun c => c.2.2.2) = 0)
    (W : ℕ → ℕ → ℕ) (fc : ∀ s ≤ 14, Forecast22 W s) :
    terminalPanel 16 26 0 (netComputed guide 0 22 0) false false g p ≤
      (dot22 w.k (Paired.load p false) true W (pickFrequency 0 g p) +
        dot22 w.k (Paired.load p false) false W (pickFrequency 0 g p)) / 2 := by
  have sz := (possible h hp 0).count
  rw [eb] at sz
  have f : Paired.load p = amounts w.k (Paired.load p false) := by
    funext x
    cases x
    · rfl
    change Paired.load p true = 14-w.k-Paired.load p false
    omega
  have eq : populationSize w.k (amounts w.k (Paired.load p false)) = 14 := by
    rw [←f]
    change w.k+Paired.load p false+Paired.load p true = 14
    omega
  have a := allPanel22 h hp eb ea W fc
  rw [f,billSum22 _ _ _ _ eq] at a
  exact a
#print axioms weightedStay22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
