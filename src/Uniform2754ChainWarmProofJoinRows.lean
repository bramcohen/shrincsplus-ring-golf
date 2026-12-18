import Uniform2754ChainWarmProofJoin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial





namespace MenuDP
namespace BatchMenu
namespace Join

def foldPair (x y z : Stream) : Stream := fun n R =>
  y n R * x 0 R + ∑ i ∈ range n,z i R * x (n-i) R

theorem Blend.eq {s x y z : Stream} (h : Blend s x y z) : x = foldPair s y z :=
  funext fun n => funext (h n)

def roll (rates : Fin 4 → Stream × Stream) : List (Fin 4) → Stream
  | [] => one
  | i::l => foldPair (roll rates l) (rates i).1 (rates i).2

def cards (J due : Fin 4 → ℕ) (rules : Rules) (n : ℕ)
    (M : Finset Wide.Ticket → Op) (V : Finset Wide.Ticket → Pass) (i : Fin 4) :=
  let C := catalogue i (J i)
  programWord (basket (J i) C (rules i) M) (fun h => V (supportedAt (J i) C h))
    one n (Draws.ceiling (J i) C) (due i)

theorem rolled (J due : Fin 4 → ℕ) (rules : Rules) (n : ℕ) (M : Finset Wide.Ticket → Op)
    {V W : Finset Wide.Ticket → Pass} (ok : ∀ C, Compatible (V C) (W C)) (l : List (Fin 4)) :
    wordLayer J due rules n M V one l =
      roll (fun i => (cards J due rules n M V i,cards J due rules n M W i)) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    let C := catalogue i (J i)
    rw [wordLayer,roll,ih]
    exact (combine (basket (J i) C (rules i) M)
      (V:=fun h => V (supportedAt (J i) C h)) (W:=fun h => W (supportedAt (J i) C h))
      (fun _ => ok _) (seed _) _ _ _).eq

theorem initial (L q : ℕ) (big : Bool) (A : Finset Wide.Ticket) :
    Compatible (earlyPass L q big A) (earlyPass L q big A) := by
  unfold earlyPass
  split
  · exact paired L _ (by intro;rfl)
  exact fun s _ _ _ _ => emptyBlend s

def ordinary (L q : ℕ) (big : Bool) (A : Finset Wide.Ticket) : Pass :=
  if A.Nonempty then transfer L (fun _ => Head.plain (fun n => cif (rateTicket q big A n)) 1)
  else fun _ => 0

theorem ending (L q : ℕ) (big : Bool) (A : Finset Wide.Ticket) :
    Compatible (Head.reduced L q big A) (ordinary L q big A) := by
  unfold Head.reduced ordinary
  split
  · exact paired L _ (by intro n;simp [Head.plain,rateTicket])
  exact fun s _ _ _ _ => emptyBlend s

theorem firstPart (L q : ℕ) (d : Fin 4) (m : Mask) (big far : Bool) (k : ℕ) :
    Blend (frontLayer L q d m big) (first L q d m big far k)
      (first L q d ∅ big far k) (first L q d ∅ big far k) := by
  have e : frontLayer L q d ∅ big = one := by
    simp [frontLayer,earlySlots,Witness.suffix,wordLayer]
  let V := fun i => transfer L (advanceCost q big (firstMenu d far i))
  have p (i : ℕ) : Compatible (V i) (V i) :=
    paired L (advanceCost q big (firstMenu d far i)) (by intro;rfl)
  have h := combine (stamps (program q d).first (stampOp q big d far)) p
    (seed (frontLayer L q d m big)) (program q d).depth 254 k
  unfold first
  simp only [e]
  split
  · exact scaled _ (paired L (advanceCost q big (anchor d)) (by intro;rfl) _ _ _ _ h)
  exact h

theorem frontEq (L q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) (big : Bool) :
    front L q d count m big =
      foldPair (frontLayer L q d m big) (front L q d count ∅ big) (front L q d count ∅ big) :=
  (merge (firstPart L q d m big false _) (firstPart L q d m big true _)).eq

#print axioms frontEq
#print axioms ending
#print axioms rolled
