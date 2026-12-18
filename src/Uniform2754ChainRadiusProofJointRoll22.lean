import Uniform2754ChainWarmProofJoined
import Uniform2754ChainWarmProofTracePilotRank
import Uniform2754ChainRadiusProofJointFold22
import Uniform2754ChainRadiusProofJointCard22x0Proof
import Uniform2754ChainRadiusProofJointCard22x1Proof
import Uniform2754ChainRadiusProofJointCard22x2Proof
import Uniform2754ChainRadiusProofJointCard22x3Proof
import Uniform2754ChainRadiusProofJointLate22x2SmallProof
import Uniform2754ChainRadiusProofJointLate22x2BigProof
import Uniform2754ChainRadiusProofJointLate22x3SmallProof
import Uniform2754ChainRadiusProofJointLate22x3BigProof
import Uniform2754ChainRadiusProofJointGrid22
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
open MenuDP MenuDP.BatchMenu MenuDP.BatchMenu.Join

def ordinaryExact (L q : ℕ) (big : Bool) (A : Finset Wide.Ticket) : Pass :=
  if A.Nonempty then BatchMenu.transfer L (fun _ => cif (rateTicket q big A 1))
  else fun _ => 0

theorem endingExact (L q : ℕ) (big : Bool) (A : Finset Wide.Ticket) :
    Join.Compatible (latePass L q big A) (ordinaryExact L q big A) := by
  unfold latePass ordinaryExact
  split
  · exact paired L _ (by intro n; simp [rateTicket])
  exact fun s _ _ _ _ => emptyBlend s

def exactBack (L q h : ℕ) (v : Mask) (big : Bool) :=
  let p := lateCard L q big (latePass L q big)
  let z := lateCard L q big (ordinaryExact L q big)
  let normal := Join.roll (fun i => (p q i,z q i)) (menuSlots (fun i => i ∈ v))
  match Wide.History2754.firstLoss (fun i => i ∈ v) [0,1,2,3] with
  | some i => if 2 ≤ i.val ∧ (∀ j,j ∈ v → j=i) then p h i else normal
  | none => normal

theorem backIdentity (L q h : ℕ) (v : Mask) (big : Bool) :
    BatchMenu.back L q h v big = exactBack L q h v big := by
  unfold BatchMenu.back exactBack
  dsimp only
  rw [rolled _ _ _ _ _ (endingExact L q big)]; rfl

theorem backPrice (q h : ℕ) (m : Mask) (big : Bool) (n s j : ℕ)
    (hs : s ≤ n) (hj : j ≤ n) (fit : exactBack n q h m big n 1 < BatchMenu.radix n) :
    finalRows q h m big n s j = pull (exactBack n q h m big) n s j := by
  rw [←backIdentity] at fit ⊢
  exact backRead q h m big n s j hs hj fit

#print axioms backPrice
end Joint
namespace Joint
open Bands.Cohorts.ChainRim
set_option exponentiation.threshold 32768

def compressedRank22 (p : ℕ) (i : Fin 16) (j : ℕ) :=
  WarmCore.amount (WarmCore.Pilot.val p) (i.val*(8+p+1)+j)

def Invoice22 :=
  ∀ p ≤ 6, ∀ D, 2 ≤ D → D ≤ 8-p → gridFee compressedRank22 p D * 2^320 ≤
     _root_.RadiusMini.R22Grid.weight (29*D+p) * common (2^500) 22

theorem ceiling22 {w : Window} {E L : ℕ} (ok : Possible 22 0 w E L freq22)
    (hl : ({0} : Mask) ∈ Bands.first 0) (pay : Invoice22) :
    histTotal 22 16 0 {0} freq22 8 0 ≤ (_root_.RadiusMini.R22Grid.answer:ℚ) / ((2^320 : ℕ):ℚ) :=
  grid22 ok hl (tableDefault 22 0 {0} 8 0 8 0)
    compressedRank22 Narrow.Carry.pilotRank pay

#print axioms ceiling22
end Joint
namespace Joint
open _root_.RadiusMini.Card
open MenuDP MenuDP.BatchMenu MenuDP.BatchMenu.Join
open MenuDP.BatchMenu.Scalar.Direct.Variable

def pass22 (L : ℕ) (big reg : Bool) : Finset Wide.Ticket → Pass :=
  if reg then ordinaryExact L 22 big else latePass L 22 big

theorem realize0 (L R n : ℕ) (big regular : Bool) (hn : n ≤ 14) :
    lateCard L 22 big (pass22 L big regular) 22 0 n R = card22 L R big regular 0 n := by
  have eq (A : Finset Wide.Ticket) :
      pass22 L big regular A = BatchMenu.transfer L (Card22x0.payAt big regular A) := by
    cases regular <;> simp only [pass22,ordinaryExact,latePass,Card22x0.payAt,
      Bool.false_eq_true,if_false,if_true] <;> split
    all_goals first | rfl | (funext x n R; cases n <;> simp [BatchMenu.transfer])
  simp only [lateCard,Join.cards,eq]
  exact Card22x0.exactCard L R big regular n hn

theorem realize1 (L R n : ℕ) (big regular : Bool) (hn : n ≤ 14) :
    lateCard L 22 big (pass22 L big regular) 22 1 n R = card22 L R big regular 1 n := by
  have eq (A : Finset Wide.Ticket) :
      pass22 L big regular A = BatchMenu.transfer L (Card22x1.payAt big regular A) := by
    cases regular <;> simp only [pass22,ordinaryExact,latePass,Card22x1.payAt,
      Bool.false_eq_true,if_false,if_true] <;> split
    all_goals first | rfl | (funext x n R; cases n <;> simp [BatchMenu.transfer])
  simp only [lateCard,Join.cards,eq]
  exact Card22x1.exactCard L R big regular n hn

theorem realize2 (L R n : ℕ) (big regular : Bool) (hn : n ≤ 14) :
    lateCard L 22 big (pass22 L big regular) 22 2 n R = card22 L R big regular 2 n := by
  have eq (A : Finset Wide.Ticket) :
      pass22 L big regular A = BatchMenu.transfer L (Card22x2.payAt big regular A) := by
    cases regular <;> simp only [pass22,ordinaryExact,latePass,Card22x2.payAt,
      Bool.false_eq_true,if_false,if_true] <;> split
    all_goals first | rfl | (funext x n R; cases n <;> simp [BatchMenu.transfer])
  simp only [lateCard,Join.cards,eq]
  exact Card22x2.exactCard L R big regular n hn

theorem realize3 (L R n : ℕ) (big regular : Bool) (hn : n ≤ 14) :
    lateCard L 22 big (pass22 L big regular) 22 3 n R = card22 L R big regular 3 n := by
  have eq (A : Finset Wide.Ticket) :
      pass22 L big regular A = BatchMenu.transfer L (Card22x3.payAt big regular A) := by
    cases regular <;> simp only [pass22,ordinaryExact,latePass,Card22x3.payAt,
      Bool.false_eq_true,if_false,if_true] <;> split
    all_goals first | rfl | (funext x n R; cases n <;> simp [BatchMenu.transfer])
  simp only [lateCard,Join.cards,eq]
  exact Card22x3.exactCard L R big regular n hn

theorem cardProof (L R n : ℕ) (big regular : Bool) (i : Fin 4) (hn : n ≤ 14) :
    lateCard L 22 big (pass22 L big regular) 22 i n R = card22 L R big regular i n := by
  fin_cases i
  · exact realize0 L R n big regular hn
  · exact realize1 L R n big regular hn
  · exact realize2 L R n big regular hn
  · exact realize3 L R n big regular hn

theorem foldProof (L R : ℕ) (big : Bool) (l : List (Fin 4)) (n : ℕ) (hn : n ≤ 14) :
    Join.roll (fun i => (lateCard L 22 big (latePass L 22 big) 22 i,
      lateCard L 22 big (ordinaryExact L 22 big) 22 i)) l n R = fold22 L R big l n := by
  induction l generalizing n with
  | nil => rfl
  | cons i l ih =>
    rw [Join.roll,Join.foldPair,fold22,←listSums,ih 0 (by omega)]
    apply congrArg₂ (·+·)
    · exact congrArg (· * _) (cardProof L R n big false i hn)
    exact sum_congr rfl fun j hj => congrArg₂ (·*·)
      (cardProof L R j big true i (by rw [mem_range] at hj; omega)) (ih (n-j) (by omega))

#print axioms foldProof
end Joint
namespace Joint
open MenuDP MenuDP.BatchMenu MenuDP.BatchMenu.Join
open Bands.Cohorts.ChainRim _root_.RadiusMini.Card
open _root_.Uniform2754.Small.Packed
set_option exponentiation.threshold 32768

theorem slotCheck : ∀ m : Fin 16,
    (m ≠ 4 → m ≠ 8 → (∀ i : Fin 4, Wide.History2754.firstLoss (fun j => j ∈ Bands.Cohorts.ChainRim.masked m) [0,1,2,3] = some i → ¬ (2 ≤ i.val ∧ ∀ j,j ∈ Bands.Cohorts.ChainRim.masked m → j=i))) ∧
    MenuDP.menuSlots (fun i => i ∈ Bands.Cohorts.ChainRim.masked m) = slots22 m := by
  intro m
  fin_cases m
  · have h : Bands.Cohorts.ChainRim.masked 0 = (∅ : Mask) := by decide +kernel
    change (0 ≠ (4 : Fin 16) → 0 ≠ (8 : Fin 16) → ∀ i : Fin 4,
      Wide.History2754.firstLoss (fun j => j ∈ Bands.Cohorts.ChainRim.masked 0) [0,1,2,3] = some i →
      ¬ (2 ≤ i.val ∧ ∀ j,j ∈ Bands.Cohorts.ChainRim.masked 0 → j=i)) ∧
      MenuDP.menuSlots (fun i => i ∈ Bands.Cohorts.ChainRim.masked 0) = slots22 0
    rw [h]
    simp [Wide.History2754.firstLoss,MenuDP.menuSlots]
    all_goals decide +kernel
  · have h : Bands.Cohorts.ChainRim.masked 1 = ({0} : Mask) := by decide +kernel
    change (1 ≠ (4 : Fin 16) → 1 ≠ (8 : Fin 16) → ∀ i : Fin 4,
      Wide.History2754.firstLoss (fun j => j ∈ Bands.Cohorts.ChainRim.masked 1) [0,1,2,3] = some i →
      ¬ (2 ≤ i.val ∧ ∀ j,j ∈ Bands.Cohorts.ChainRim.masked 1 → j=i)) ∧
      MenuDP.menuSlots (fun i => i ∈ Bands.Cohorts.ChainRim.masked 1) = slots22 1
    rw [h]
    simp [Wide.History2754.firstLoss,MenuDP.menuSlots]
    all_goals decide +kernel
  · have h : Bands.Cohorts.ChainRim.masked 2 = ({1} : Mask) := by decide +kernel
    change (2 ≠ (4 : Fin 16) → 2 ≠ (8 : Fin 16) → ∀ i : Fin 4,
      Wide.History2754.firstLoss (fun j => j ∈ Bands.Cohorts.ChainRim.masked 2) [0,1,2,3] = some i →
      ¬ (2 ≤ i.val ∧ ∀ j,j ∈ Bands.Cohorts.ChainRim.masked 2 → j=i)) ∧
      MenuDP.menuSlots (fun i => i ∈ Bands.Cohorts.ChainRim.masked 2) = slots22 2
    rw [h]
    simp [Wide.History2754.firstLoss,MenuDP.menuSlots]
    all_goals decide +kernel
  · have h : Bands.Cohorts.ChainRim.masked 3 = ({0,1} : Mask) := by decide +kernel
    change (3 ≠ (4 : Fin 16) → 3 ≠ (8 : Fin 16) → ∀ i : Fin 4,
      Wide.History2754.firstLoss (fun j => j ∈ Bands.Cohorts.ChainRim.masked 3) [0,1,2,3] = some i →
      ¬ (2 ≤ i.val ∧ ∀ j,j ∈ Bands.Cohorts.ChainRim.masked 3 → j=i)) ∧
      MenuDP.menuSlots (fun i => i ∈ Bands.Cohorts.ChainRim.masked 3) = slots22 3
    rw [h]
    simp [Wide.History2754.firstLoss,MenuDP.menuSlots]
    all_goals decide +kernel
  · have h : Bands.Cohorts.ChainRim.masked 4 = ({2} : Mask) := by decide +kernel
    change (4 ≠ (4 : Fin 16) → 4 ≠ (8 : Fin 16) → ∀ i : Fin 4,
      Wide.History2754.firstLoss (fun j => j ∈ Bands.Cohorts.ChainRim.masked 4) [0,1,2,3] = some i →
      ¬ (2 ≤ i.val ∧ ∀ j,j ∈ Bands.Cohorts.ChainRim.masked 4 → j=i)) ∧
      MenuDP.menuSlots (fun i => i ∈ Bands.Cohorts.ChainRim.masked 4) = slots22 4
    rw [h]
    simp [Wide.History2754.firstLoss,MenuDP.menuSlots]
    all_goals decide +kernel
  · have h : Bands.Cohorts.ChainRim.masked 5 = ({0,2} : Mask) := by decide +kernel
    change (5 ≠ (4 : Fin 16) → 5 ≠ (8 : Fin 16) → ∀ i : Fin 4,
      Wide.History2754.firstLoss (fun j => j ∈ Bands.Cohorts.ChainRim.masked 5) [0,1,2,3] = some i →
      ¬ (2 ≤ i.val ∧ ∀ j,j ∈ Bands.Cohorts.ChainRim.masked 5 → j=i)) ∧
      MenuDP.menuSlots (fun i => i ∈ Bands.Cohorts.ChainRim.masked 5) = slots22 5
    rw [h]
    simp [Wide.History2754.firstLoss,MenuDP.menuSlots]
    all_goals decide +kernel
  · have h : Bands.Cohorts.ChainRim.masked 6 = ({1,2} : Mask) := by decide +kernel
    change (6 ≠ (4 : Fin 16) → 6 ≠ (8 : Fin 16) → ∀ i : Fin 4,
      Wide.History2754.firstLoss (fun j => j ∈ Bands.Cohorts.ChainRim.masked 6) [0,1,2,3] = some i →
      ¬ (2 ≤ i.val ∧ ∀ j,j ∈ Bands.Cohorts.ChainRim.masked 6 → j=i)) ∧
      MenuDP.menuSlots (fun i => i ∈ Bands.Cohorts.ChainRim.masked 6) = slots22 6
    rw [h]
    simp [Wide.History2754.firstLoss,MenuDP.menuSlots]
    all_goals decide +kernel
  · have h : Bands.Cohorts.ChainRim.masked 7 = ({0,1,2} : Mask) := by decide +kernel
    change (7 ≠ (4 : Fin 16) → 7 ≠ (8 : Fin 16) → ∀ i : Fin 4,
      Wide.History2754.firstLoss (fun j => j ∈ Bands.Cohorts.ChainRim.masked 7) [0,1,2,3] = some i →
      ¬ (2 ≤ i.val ∧ ∀ j,j ∈ Bands.Cohorts.ChainRim.masked 7 → j=i)) ∧
      MenuDP.menuSlots (fun i => i ∈ Bands.Cohorts.ChainRim.masked 7) = slots22 7
    rw [h]
    simp [Wide.History2754.firstLoss,MenuDP.menuSlots]
    all_goals decide +kernel
  · have h : Bands.Cohorts.ChainRim.masked 8 = ({3} : Mask) := by decide +kernel
    change (8 ≠ (4 : Fin 16) → 8 ≠ (8 : Fin 16) → ∀ i : Fin 4,
      Wide.History2754.firstLoss (fun j => j ∈ Bands.Cohorts.ChainRim.masked 8) [0,1,2,3] = some i →
      ¬ (2 ≤ i.val ∧ ∀ j,j ∈ Bands.Cohorts.ChainRim.masked 8 → j=i)) ∧
      MenuDP.menuSlots (fun i => i ∈ Bands.Cohorts.ChainRim.masked 8) = slots22 8
    rw [h]
    simp [Wide.History2754.firstLoss,MenuDP.menuSlots]
    all_goals decide +kernel
  · have h : Bands.Cohorts.ChainRim.masked 9 = ({0,3} : Mask) := by decide +kernel
    change (9 ≠ (4 : Fin 16) → 9 ≠ (8 : Fin 16) → ∀ i : Fin 4,
      Wide.History2754.firstLoss (fun j => j ∈ Bands.Cohorts.ChainRim.masked 9) [0,1,2,3] = some i →
      ¬ (2 ≤ i.val ∧ ∀ j,j ∈ Bands.Cohorts.ChainRim.masked 9 → j=i)) ∧
      MenuDP.menuSlots (fun i => i ∈ Bands.Cohorts.ChainRim.masked 9) = slots22 9
    rw [h]
    simp [Wide.History2754.firstLoss,MenuDP.menuSlots]
    all_goals decide +kernel
  · have h : Bands.Cohorts.ChainRim.masked 10 = ({1,3} : Mask) := by decide +kernel
    change (10 ≠ (4 : Fin 16) → 10 ≠ (8 : Fin 16) → ∀ i : Fin 4,
      Wide.History2754.firstLoss (fun j => j ∈ Bands.Cohorts.ChainRim.masked 10) [0,1,2,3] = some i →
      ¬ (2 ≤ i.val ∧ ∀ j,j ∈ Bands.Cohorts.ChainRim.masked 10 → j=i)) ∧
      MenuDP.menuSlots (fun i => i ∈ Bands.Cohorts.ChainRim.masked 10) = slots22 10
    rw [h]
    simp [Wide.History2754.firstLoss,MenuDP.menuSlots]
    all_goals decide +kernel
  · have h : Bands.Cohorts.ChainRim.masked 11 = ({0,1,3} : Mask) := by decide +kernel
    change (11 ≠ (4 : Fin 16) → 11 ≠ (8 : Fin 16) → ∀ i : Fin 4,
      Wide.History2754.firstLoss (fun j => j ∈ Bands.Cohorts.ChainRim.masked 11) [0,1,2,3] = some i →
      ¬ (2 ≤ i.val ∧ ∀ j,j ∈ Bands.Cohorts.ChainRim.masked 11 → j=i)) ∧
      MenuDP.menuSlots (fun i => i ∈ Bands.Cohorts.ChainRim.masked 11) = slots22 11
    rw [h]
    simp [Wide.History2754.firstLoss,MenuDP.menuSlots]
    all_goals decide +kernel
  · have h : Bands.Cohorts.ChainRim.masked 12 = ({2,3} : Mask) := by decide +kernel
    change (12 ≠ (4 : Fin 16) → 12 ≠ (8 : Fin 16) → ∀ i : Fin 4,
      Wide.History2754.firstLoss (fun j => j ∈ Bands.Cohorts.ChainRim.masked 12) [0,1,2,3] = some i →
      ¬ (2 ≤ i.val ∧ ∀ j,j ∈ Bands.Cohorts.ChainRim.masked 12 → j=i)) ∧
      MenuDP.menuSlots (fun i => i ∈ Bands.Cohorts.ChainRim.masked 12) = slots22 12
    rw [h]
    simp [Wide.History2754.firstLoss,MenuDP.menuSlots]
    all_goals decide +kernel
  · have h : Bands.Cohorts.ChainRim.masked 13 = ({0,2,3} : Mask) := by decide +kernel
    change (13 ≠ (4 : Fin 16) → 13 ≠ (8 : Fin 16) → ∀ i : Fin 4,
      Wide.History2754.firstLoss (fun j => j ∈ Bands.Cohorts.ChainRim.masked 13) [0,1,2,3] = some i →
      ¬ (2 ≤ i.val ∧ ∀ j,j ∈ Bands.Cohorts.ChainRim.masked 13 → j=i)) ∧
      MenuDP.menuSlots (fun i => i ∈ Bands.Cohorts.ChainRim.masked 13) = slots22 13
    rw [h]
    simp [Wide.History2754.firstLoss,MenuDP.menuSlots]
    all_goals decide +kernel
  · have h : Bands.Cohorts.ChainRim.masked 14 = ({1,2,3} : Mask) := by decide +kernel
    change (14 ≠ (4 : Fin 16) → 14 ≠ (8 : Fin 16) → ∀ i : Fin 4,
      Wide.History2754.firstLoss (fun j => j ∈ Bands.Cohorts.ChainRim.masked 14) [0,1,2,3] = some i →
      ¬ (2 ≤ i.val ∧ ∀ j,j ∈ Bands.Cohorts.ChainRim.masked 14 → j=i)) ∧
      MenuDP.menuSlots (fun i => i ∈ Bands.Cohorts.ChainRim.masked 14) = slots22 14
    rw [h]
    simp [Wide.History2754.firstLoss,MenuDP.menuSlots]
    all_goals decide +kernel
  · have h : Bands.Cohorts.ChainRim.masked 15 = ({0,1,2,3} : Mask) := by decide +kernel
    change (15 ≠ (4 : Fin 16) → 15 ≠ (8 : Fin 16) → ∀ i : Fin 4,
      Wide.History2754.firstLoss (fun j => j ∈ Bands.Cohorts.ChainRim.masked 15) [0,1,2,3] = some i →
      ¬ (2 ≤ i.val ∧ ∀ j,j ∈ Bands.Cohorts.ChainRim.masked 15 → j=i)) ∧
      MenuDP.menuSlots (fun i => i ∈ Bands.Cohorts.ChainRim.masked 15) = slots22 15
    rw [h]
    simp [Wide.History2754.firstLoss,MenuDP.menuSlots]
    all_goals decide +kernel

theorem ordinaryBack22 {m : Fin 16} (s4 : m ≠ 4) (s8 : m ≠ 8)
    (R h n : ℕ) (big : Bool) (hn : n ≤ 14) :
    BatchMenu.back 14 22 h (Bands.Cohorts.ChainRim.masked m) big n R = fold22 14 R big (slots22 m) n := by
  rw [backIdentity]
  have ok := (slotCheck m).1 s4 s8
  have norm := foldProof 14 R big (slots22 m) n hn
  unfold exactBack
  rw [(slotCheck m).2]
  cases e : Wide.History2754.firstLoss (fun i => i ∈ Bands.Cohorts.ChainRim.masked m) [0,1,2,3] with
  | none => exact norm
  | some i =>
    simp only [if_neg (ok i e)]
    exact norm

theorem ordinaryPrice22 {m : Fin 16} (s4 : m ≠ 4) (s8 : m ≠ 8)
    (h n a j : ℕ) (big : Bool) (hn : n ≤ 14) (ha : a ≤ 14) (hj : j ≤ 14) :
    finalRows 22 h (Bands.Cohorts.ChainRim.masked m) big n a j =
    limb (2^928) (fold22 14 (2^928) big (slots22 m) n) (a*15+j) := by
  have small := fit m big ⟨n,by omega⟩
  rw [←ordinaryBack22 s4 s8 _ h _ _ hn]
  exact (BatchMenu.read (backOk 14 22 h (Bands.Cohorts.ChainRim.masked m) big) _ n a j hn ha hj
    (by rw [ordinaryBack22 s4 s8 _ _ _ _ hn];exact small)).symm

#print axioms ordinaryPrice22
end Joint
namespace Joint
open MenuDP MenuDP.BatchMenu MenuDP.BatchMenu.Scalar.Direct.Variable
open Bands.Cohorts.ChainRim
open _root_.Uniform2754.Small.Packed _root_.RadiusMini.Card
set_option exponentiation.threshold 300000

def special2 (big : Bool) (p e a j : ℕ) :=
  let word := if big then
      if p ≤ 2 then WarmMini.Tail.Late22x2Big.expected10 e else WarmMini.Tail.Late22x2Big.expected11 e
    else if p ≤ 2 then WarmMini.Tail.Late22x2Small.expected10 e else WarmMini.Tail.Late22x2Small.expected11 e
  limb (BatchMenu.radix e) word (a*(e+1)+j)

theorem getSpecial2 (big : Bool) (p e a j u : ℕ) (hp : p ≤ 6)
    (hen : e ≤ 14) (hes : big = false → e ≤ 12) (ha : a ≤ e) (hj : j ≤ e) :
    finalRows 22 (lateClass (Bands.Cohorts.ChainRim.masked 4) (neutral 22 0 8 0 8 0 p 0 u).limit)
      (Bands.Cohorts.ChainRim.masked 4) big e a j = special2 big p e a j := by
  have mv : Bands.Cohorts.ChainRim.masked 4 = ({2} : Mask) := by decide +kernel
  have cl : lateClass (Bands.Cohorts.ChainRim.masked 4) (neutral 22 0 8 0 8 0 p 0 u).limit =
      if p ≤ 2 then 10 else 11 := by
    rw [lateClass,if_pos (show PackedRow.isolated (Bands.Cohorts.ChainRim.masked 4) from ⟨2,by decide,mv⟩)]
    change min 11 (if 22-(22-8-p) ≤ 5 then 22-(22-8-p) else
      min 22 (blockLimit (22-(22-8-p)))) = _
    unfold blockLimit
    split_ifs <;> omega
  rw [cl,mv]
  cases big
  · by_cases low : p ≤ 2
    · simpa [special2,low] using Late22x2Small.allRows10 e a j (hes rfl) ha hj
    simpa [special2,low] using Late22x2Small.allRows11 e a j (hes rfl) ha hj
  by_cases low : p ≤ 2
  · simpa [special2,low] using Late22x2Big.allRows10 e a j hen ha hj
  simpa [special2,low] using Late22x2Big.allRows11 e a j hen ha hj

def special3 (big : Bool) (p e a j : ℕ) :=
  let word := if big then
      if p ≤ 2 then WarmMini.Tail.Late22x3Big.expected10 e else WarmMini.Tail.Late22x3Big.expected11 e
    else if p ≤ 2 then WarmMini.Tail.Late22x3Small.expected10 e else WarmMini.Tail.Late22x3Small.expected11 e
  limb (BatchMenu.radix e) word (a*(e+1)+j)

theorem getSpecial3 (big : Bool) (p e a j u : ℕ) (hp : p ≤ 6)
    (hen : e ≤ 14) (hes : big = false → e ≤ 12) (ha : a ≤ e) (hj : j ≤ e) :
    finalRows 22 (lateClass (Bands.Cohorts.ChainRim.masked 8) (neutral 22 0 8 0 8 0 p 0 u).limit)
      (Bands.Cohorts.ChainRim.masked 8) big e a j = special3 big p e a j := by
  have mv : Bands.Cohorts.ChainRim.masked 8 = ({3} : Mask) := by decide +kernel
  have cl : lateClass (Bands.Cohorts.ChainRim.masked 8) (neutral 22 0 8 0 8 0 p 0 u).limit =
      if p ≤ 2 then 10 else 11 := by
    rw [lateClass,if_pos (show PackedRow.isolated (Bands.Cohorts.ChainRim.masked 8) from ⟨3,by decide,mv⟩)]
    change min 11 (if 22-(22-8-p) ≤ 5 then 22-(22-8-p) else
      min 22 (blockLimit (22-(22-8-p)))) = _
    unfold blockLimit
    split_ifs <;> omega
  rw [cl,mv]
  cases big
  · by_cases low : p ≤ 2
    · simpa [special3,low] using Late22x3Small.allRows10 e a j (hes rfl) ha hj
    simpa [special3,low] using Late22x3Small.allRows11 e a j (hes rfl) ha hj
  by_cases low : p ≤ 2
  · simpa [special3,low] using Late22x3Big.allRows10 e a j hen ha hj
  simpa [special3,low] using Late22x3Big.allRows11 e a j hen ha hj

def back22 (m : Fin 16) (big : Bool) (p e a j : ℕ) :=
  if m=4 then special2 big p e a j else if m=8 then special3 big p e a j else
  limb (2^928) (fold22 14 (2^928) big (slots22 m) e) (a*15+j)

theorem back22Eq (m : Fin 16) (big : Bool) (p e a j u : ℕ) (hp : p ≤ 6)
    (hen : e ≤ 14) (hes : big = false → e ≤ 12) (ha : a ≤ e) (hj : j ≤ e) :
    finalRows 22 (lateClass (Bands.Cohorts.ChainRim.masked m) (neutral 22 0 8 0 8 0 p 0 u).limit)
      (Bands.Cohorts.ChainRim.masked m) big e a j = back22 m big p e a j := by
  unfold back22
  split
  · subst m; exact getSpecial2 big p e a j u hp hen hes ha hj
  rename_i s4
  split
  · subst m; exact getSpecial3 big p e a j u hp hen hes ha hj
  rename_i s8
  exact ordinaryPrice22 s4 s8 _ _ _ _ big hen (ha.trans hen) (hj.trans hen)

#print axioms back22Eq
end Joint
namespace Joint
open Reentry.Uniform2754.HighSource.Rolling.RimArithmetic

theorem whenHigh {c : ℕ} (hc : 6 ≤ c) (n k j : ℕ) :
    sleepy (bare c) n k j = if j=0 then denominator 0 * 2048^n else 0 := by
  induction n generalizing k j with
  | zero => simp [sleepy,bare,hc]
  | succ n ih =>
    rw [sleepy,ih,ih,if_neg (by omega : j+1 ≠ 0),mul_zero,add_zero,pow_succ]
    split <;> ring

def slice22 (p D u a j : ℕ) :=
  if 6 ≤ u then if j=0 then denominator 0 * 2048^(22-u-(D+a)) else 0
  else sleepy (bare u) (22-u-(D+a)) (14+p-u-a) j

theorem sliceEq (p D u a j : ℕ) (hu : u ≤ 8+p) (h : p+D ≤ 8) :
    let z := neutral 22 0 8 0 8 0 p 0 u
    sleepy (bare z.ctx.active) (tailSleep z D 0 a) (z.ctx.recent-0-a) j =
      slice22 p D u a j := by
  intro z
  have eq : z.ctx.recent = 14+p-u := by
    change 22-u-(22-8-p)+(22-8-8+0-0) = _
    omega
  have ee : tailSleep z D 0 a = 22-u-(D+a) := by
    unfold tailSleep
    rw [eq]
    change max (22-u-(D+a)) (14+p-u-0-a) = _
    omega
  rw [eq,ee,Nat.sub_zero]
  change sleepy (bare u) _ _ j = _
  unfold slice22
  split
  · rename_i h6
    exact whenHigh h6 _ _ _
  rfl

def cheapDigit (m : Fin 16) (p D u a j : ℕ) :=
  integerGroup 22 0 8 (neutral 22 0 8 0 8 0 p 0 0).limit {0}
    (Bands.Cohorts.ChainRim.masked m) D j a * (D.factorial * (6:ℕ).descFactorial a) *
    slice22 p D u a j

theorem digitEq22 (m : Fin 16) (p D u a j : ℕ) (hu : u ≤ 8+p) (h : p+D ≤ 8) (ha : a ≤ 6) :
    dotDigit (neutral 22 0 8 0 8 0 p 0 u) 22 0 8 {0}
      (Bands.Cohorts.ChainRim.masked m) D 0 a j =
      cheapDigit m p D u a j * 2048^(66+u) := by
  let z := neutral 22 0 8 0 8 0 p 0 u
  have ex : z.ctx.extra = 6 := by
    change 22-8-p-(8-p) = 6
    omega
  have scale : 4*22-(D+a+tailSleep z D 0 a) = 66+u := by
    unfold tailSleep
    change 4*22-(D+a+max (22-u-(D+a)) (22-u-(22-8-p)+(22-8-8+0-0)-0-a)) = _
    omega
  unfold dotDigit
  rw [sliceEq p D u a j hu h]
  unfold z at ex scale
  rw [ex,scale]
  rfl

#print axioms digitEq22
end Joint
namespace Joint
open MenuDP
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim

def work22 (m : Fin 16) (p D j a : ℕ) :=
  ∑ B ∈ ([.short,.early,.late] : List Region).toFinset, ∑ r ∈ range 23,
    sparseCell 22 D j a r B front22 (fun e i => back22 m B.high p e a i)

theorem workEq22 (m : Fin 16) (p D j a : ℕ) (hp : p ≤ 6) (hD : D ≤ 8) (ha : a ≤ 6) :
    integerGroup 22 0 8 (neutral 22 0 8 0 8 0 p 0 0).limit {0} (Bands.Cohorts.ChainRim.masked m) D j a =
      work22 m p D j a := by
  rw [groupRead22 _ _ _ _ _ hD]
  simp only [fastGroup22,work22,sparseCell,loopEq]
  refine sum_congr rfl fun B _ => sum_congr rfl fun r _ => sum_congr rfl fun x _ =>
    sum_congr rfl fun h hh => ?_
  rw [mem_range] at hh
  split
  · by_cases ok : rightWeight B a r (D-x+a+r) (j-(h-r)) = 0
    · simp only [ok,mul_zero]
    have short : B.high=false → D-x+a+r ≤ 12 := by
      intro e
      have n : B=.short := by simpa [Region.high] using e
      subst B
      by_contra bad
      simp [rightWeight,Region.right,bad] at ok
    rw [back22Eq m B.high p (D-x+a+r) a (j-(h-r)) 0 hp (by omega) short (by omega) (by omega)]
  rfl

#print axioms workEq22
end Joint
end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
