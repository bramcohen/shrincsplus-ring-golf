import Uniform2754ChainWarmProofMenuZero
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
open Polynomial
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
namespace MenuDP
namespace BatchMenu
namespace Join

/-- A suffix with no tickets leaves the first fee in force. A positive
suffix makes every further fee ordinary. -/
def Blend (suffix x first usual : Stream) :=
  ∀ n R, x n R = first n R * suffix 0 R +
    ∑ i ∈ range n,usual i R * suffix (n-i) R

variable {s x y z a b c : Stream}

theorem seed (s : Stream) : Blend s s one one := by
  intro n R
  cases n with
  | zero => simp [one]
  | succ n =>
    rw [sum_range_succ']
    simp [one]

theorem emptyBlend (s : Stream) : Blend s 0 0 0 := by intro n R;simp

theorem merge (h : Blend s x y z) (k : Blend s a b c) :
    Blend s (x+a) (y+b) (z+c) := by
  intro n R
  simp only [Pi.add_apply,h n R,k n R,add_mul,sum_add_distrib]
  ring

theorem totalBlend {I : Type} [DecidableEq I] {X Y Z : I → Stream} (u : Finset I)
    (h : ∀ i ∈ u,Blend s (X i) (Y i) (Z i)) :
    Blend s (∑ i ∈ u,X i) (∑ i ∈ u,Y i) (∑ i ∈ u,Z i) := by
  induction u using Finset.induction_on with
  | empty => simp only [sum_empty];exact emptyBlend _
  | @insert i u hi ih =>
    rw [sum_insert hi,sum_insert hi,sum_insert hi]
    exact merge (h i (mem_insert_self ..)) (ih fun j hj => h j (mem_insert_of_mem hj))

theorem scaled (k : ℕ) (h : Blend s x y z) :
    Blend s (times k x) (times k y) (times k z) := by
  intro n R
  simp only [times,h n R,mul_add,mul_sum,mul_assoc]

def Compatible (f g : Pass) := ∀ s x y z,Blend s x y z → Blend s (f x) (f y) (g z)

theorem paired (L : ℕ) (v : ℕ → Ticket) (e : ∀ n, v (n+1) = v 1) :
    Compatible (transfer L v) (transfer L (fun _ => v 1)) := by
  intro s x y z h n R
  cases n with
  | zero => simp [transfer]
  | succ n =>
    rw [sum_range_succ']
    simp only [transfer,h n R,zero_mul,add_zero,Nat.succ_sub_succ_eq_sub]
    cases n with
    | zero => simp [mul_assoc]
    | succ n => simp only [e n,mul_add,mul_sum,mul_assoc]

theorem repeated {f g : Pass} (p : Compatible f g) (h : Blend s x y z) (m : ℕ) :
    Blend s (repeatPass f x m) (repeatPass f y m) (repeatPass g z m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact p _ _ _ _ ih

theorem combine (T : Recipe) {V W : ℕ → Pass} (p : ∀ i,Compatible (V i) (W i))
    (hx : Blend s x y z) (d h k : ℕ) :
    Blend s (programWord T V x d h k) (programWord T V y d h k) (programWord T W z d h k) := by
  induction d generalizing h k with
  | zero => exact hx
  | succ d ih =>
    rw [programWord,programWord,programWord]
    by_cases g : k=0
    · simp only [if_pos g];exact hx
    simp only [if_neg g]
    cases T.quote h k with
    | stop => exact hx
    | draw =>
      apply totalBlend
      intro i _
      exact scaled _ (p i _ _ _ _ (ih _ _))
    | split l =>
      by_cases e : k ≤ l*h
      · simp only [if_pos e]
        apply totalBlend
        intro m _
        apply scaled
        apply repeated (p h)
        split
        · exact hx
        exact ih _ _
      simp only [if_neg e]
      exact hx
end Join
end BatchMenu
end MenuDP
end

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
end Join
end BatchMenu
end MenuDP
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
