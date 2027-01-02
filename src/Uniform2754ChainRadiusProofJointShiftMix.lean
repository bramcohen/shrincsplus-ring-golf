import Uniform2754ChainRadiusProofJointShiftAge
import Uniform2754ChainRadiusProofJointShiftTags
import Uniform2754ChainRadiusProofJointShiftLastTag
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 32000
section
section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric


def issue (u b q : ℕ) (w : Window) (i j : Bool) (F : Paired.Duty.Numeric.Kernel) (r : ℕ) :=
  let e := r%(q+1)
  let l := r/(q+1)
  let n := fun a : Bool => if a then l else e
  let k := populationSize w.k n
  if w.k+w.x+e+l ≤ q then
    (den u b)^(q-(e+l)) * (16*radix b)^(q-(w.k+e+l)) *
      ∑ s ∈ range (k+1), ∑ h : Bool, ∑ t : Fin 4, modeWord u b w.k n i j s h t *
         F h true (Paired.Duty.fullStep w q k s t.val)
  else 0

theorem rateEq (u b q : ℕ) (w : Window) (i j : Bool) (F : Paired.Duty.Numeric.Kernel) (r : ℕ) :
    targetWord u b q w i j (Paired.Duty.Numeric.selectPaid F) r = issue u b q w i j F r := by
  simp only [targetWord,issue,rankFold]

theorem paidAgain (u b q : ℕ) (w : Window) (i : Bool) (F : Paired.Duty.Numeric.Kernel) (r : ℕ) :
    targetWord u b q w i true F r = issue u b q w i true F r := by
  rw [←rateEq]
  simp only [targetWord,sharedAmount,Paired.Duty.Numeric.selectPaid,Paired.paid,Bool.true_or,if_true]

theorem ageRates (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11)
    (hb : b.val ≠ 7) (I : Finset Marked) (v : Marked → ℕ) :
    let u := Event.width i
    let F := rollFee u q (continuationFee R i q d) (7-(b.val+1))
    (∑ s ∈ I,v s * deckFee R i q d b s) =
      ∑ y ∈ I.image young, ∑ r ∈ range ((q+1)^2), groupedWord u b.val q I v y r *
        issue u b.val q (Paired.Duty.start y) false false F r := by
  simp only [ageDeck R i q d b hb,rateEq]
#print axioms ageRates
end Reuse
end

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric


def normalized (u b q : ℕ) (w : Window) (i j : Bool) (F : Paired.Duty.Numeric.Kernel) (r : ℕ) :=
  let e := r%(q+1)
  let l := r/(q+1)
  let n := fun a : Bool => if a then l else e
  let k := populationSize w.k n
  if w.k+w.x+e+l ≤ q then
    (den u b)^(q-(e+l)) * (16*radix b)^(q-(w.k+e+l)) *
      ∑ s ∈ range (k+1), ∑ h : Bool, ∑ t : Fin 4, modeWord u b w.k n i j s h t *
         F h true (Paired.Duty.fullStep w q k s (if s=k then 0 else t.val))
  else 0


theorem normalIssue (u b q : ℕ) (w : Window) (i j : Bool) (F : Paired.Duty.Numeric.Kernel) (r : ℕ) :
    issue u b q w i j F r = normalized u b q w i j F r := by
  unfold issue normalized
  dsimp only
  split
  · refine congrArg (_ * ·) (sum_congr rfl fun s _ => sum_congr rfl fun h _ => sum_congr rfl fun t _ => ?_)
    split
    · next eq =>
      subst s
      by_cases ht : t.val = 0
      · rw [ht]
      rw [noLastMode _ _ _ _ _ _ _ t ht,zero_mul,zero_mul]
    rfl
  rfl

theorem normalRates (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11)
    (hb : b.val ≠ 7) (I : Finset Marked) (v : Marked → ℕ) :
    let u := Event.width i
    let F := rollFee u q (continuationFee R i q d) (7-(b.val+1))
    (∑ s ∈ I,v s * deckFee R i q d b s) =
      ∑ y ∈ I.image young, ∑ r ∈ range ((q+1)^2), groupedWord u b.val q I v y r *
        normalized u b.val q (Paired.Duty.start y) false false F r := by
  simp only [ageRates R i q d b hb,normalIssue]
#print axioms normalRates
end Reuse
end

section
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric



def lane (q n e : ℕ) := e+(q+1)*(n-e)

theorem laneParts {q n e : ℕ} (hn : n ≤ q) (he : e ≤ n) :
    lane q n e % (q+1) = e ∧ lane q n e / (q+1) = n-e := by
  have h : e < q+1 := by omega
  simp [lane,Nat.add_mul_div_left,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]

theorem laneTotal (q : ℕ) (G : ℕ → ℕ)
    (h : ∀ r, q < r%(q+1)+r/(q+1) → G r = 0) :
    (∑ r ∈ range ((q+1)^2), G r) =
      ∑ n ∈ range (q+1), ∑ e ∈ range (n+1), G (lane q n e) := by
  let I := (range ((q+1)^2)).filter (fun r => r%(q+1)+r/(q+1) ≤ q)
  let J := (range (q+1)).sigma (fun n => range (n+1))
  have H : ∑ r ∈ I, G r = ∑ r ∈ range ((q+1)^2), G r := by
    refine sum_subset (filter_subset _ _) ?_
    intro r hr hi
    exact h r (lt_of_not_ge (fun hn => hi (mem_filter.mpr ⟨hr,hn⟩)))
  rw [←H]
  symm
  trans ∑ p ∈ J, G (lane q p.1 p.2)
  · simp only [J,sum_sigma]
  refine sum_bij' (fun p _ => lane q p.1 p.2)
    (fun r _ => ⟨r%(q+1)+r/(q+1),r%(q+1)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,e⟩ hp
    simp [J] at hp
    obtain ⟨hm,hd⟩ := laneParts (q:=q) (n:=n) (e:=e) (by omega) (by omega)
    simp only [I,mem_filter,mem_range,pow_two,← Nat.div_lt_iff_lt_mul (Nat.succ_pos q),hm,hd]
    omega
  · intro r hr
    simp [I] at hr
    simp [J]; omega
  · rintro ⟨n,e⟩ hp
    simp [J] at hp
    obtain ⟨hm,hd⟩ := laneParts (q:=q) (n:=n) (e:=e) (by omega) (by omega)
    simp [hm,hd];omega
  · intro r _
    simp [lane,Nat.mod_add_div]
  · intros;rfl

#print axioms laneTotal
end Reuse
end

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair
open PhysicalSum.ChainRim.Duty.LatePair.Joint


set_option exponentiation.threshold 1500000



open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 2600000


open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open PhysicalSum.ChainRim.Temperature (Current)


namespace Reuse
open Forward
local notation "Evt" => Fin 11 → Marked → ℚ
local notation "MaxEvt" => Fin 11 → ℕ → ℚ



open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open LeanBridge (binding replayAt replayUpper)


open Paired.Duty.Numeric



def bill (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ) (n s : ℕ) (h : Bool) (t : Fin 4) :=
  ∑ e ∈ range (n+1), M (lane q n e) * modeWord u b w.k (fun a => if a then n-e else e) i j s h t

def foldedCost (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ) (F : Paired.Duty.Numeric.Kernel) (n : ℕ) :=
  if w.k+w.x+n ≤ q then
    (den u b)^(q-n) * (16*radix b)^(q-(w.k+n)) *
     ∑ s ∈ range (w.k+n+1), ∑ h : Bool, ∑ t : Fin 4, bill u b q w i j M n s h t *
       F h true (Paired.Duty.fullStep w q (w.k+n) s (if s=w.k+n then 0 else t.val))
  else 0

theorem foldLane (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ) (F : Paired.Duty.Numeric.Kernel)
    (n : ℕ) (hn : n ≤ q) :
    (∑ e ∈ range (n+1), M (lane q n e) * normalized u b q w i j F (lane q n e)) =
      foldedCost u b q w i j M F n := by
  unfold foldedCost
  split
  · next ok =>

    let K (s : ℕ) (h : Bool) (t : Fin 4) :=
       F h true (Paired.Duty.fullStep w q (w.k+n) s (if s=w.k+n then 0 else t.val))
    let V (e s : ℕ) (h : Bool) (t : Fin 4) :=
       modeWord u b w.k (fun a => if a then n-e else e) i j s h t
    let L := (den u b)^(q-n) * (16*radix b)^(q-(w.k+n))
    trans ∑ e ∈ range (n+1), L * (∑ s ∈ range (w.k+n+1), ∑ h : Bool, ∑ t : Fin 4,
        M (lane q n e) * V e s h t * K s h t)
    · refine sum_congr rfl fun e he => ?_
      have he' : e ≤ n := Nat.le_of_lt_succ (mem_range.mp he)
      obtain ⟨hm,hd⟩ := laneParts hn he'
      have hp : populationSize w.k (fun a => if a then n-e else e) = w.k+n := by
        simp [populationSize]; omega
      have lt : w.k+w.x+e+(n-e) ≤ q := by omega
      simp only [normalized,hm,hd,hp,if_pos lt,show e+(n-e)=n by omega,
        show w.k+e+(n-e)=w.k+n by omega,L,V,K,mul_sum]
      refine sum_congr rfl fun s _ => sum_congr rfl fun h _ => sum_congr rfl fun t _ => ?_
      ac_rfl
    rw [← mul_sum]
    refine congrArg (L * ·) ?_
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun h _ => ?_
    rw [sum_comm]
    simp only [bill,sum_mul,V,K]
  · next bad =>
    refine sum_eq_zero fun e he => ?_
    have he' : e ≤ n := Nat.le_of_lt_succ (mem_range.mp he)
    obtain ⟨hm,hd⟩ := laneParts hn he'
    simp only [normalized,hm,hd,Nat.add_assoc,Nat.add_sub_of_le he']
    rw [if_neg (by omega), mul_zero]


theorem foldAll (u b q : ℕ) (w : Window) (i j : Bool) (M : ℕ → ℕ) (F : Paired.Duty.Numeric.Kernel) :
    (∑ r ∈ range ((q+1)^2), M r * normalized u b q w i j F r) =
      ∑ n ∈ range (q+1), foldedCost u b q w i j M F n := by
  rw [laneTotal]
  · exact sum_congr rfl fun n hn => foldLane u b q w i j M F n (Nat.le_of_lt_succ (mem_range.mp hn))
  · intro r hr
    unfold normalized
    dsimp only
    rw [if_neg (by omega),mul_zero]

theorem foldedRates (R : ℕ) (i : Fin 3) (q : ℕ) (d : Fin 4) (b : Fin 11)
    (hb : b.val ≠ 7) (I : Finset Marked) (v : Marked → ℕ) :
    let u := Event.width i
    let F := rollFee u q (continuationFee R i q d) (7-(b.val+1))
    (∑ s ∈ I,v s * deckFee R i q d b s) =
      ∑ y ∈ I.image young, ∑ n ∈ range (q+1),
        foldedCost u b.val q (Paired.Duty.start y) false false (groupedWord u b.val q I v y) F n := by
  simp only [normalRates R i q d b hb,foldAll]
#print axioms foldedRates
end Reuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
