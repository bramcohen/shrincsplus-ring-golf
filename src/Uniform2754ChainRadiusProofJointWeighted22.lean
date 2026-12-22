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

theorem panel22 [Fact _root_.Uniform2754.WarmReplay] (h : Tagged 7 g w) (hp : Paired.weight g 16 7 p ≠ 0)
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
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
