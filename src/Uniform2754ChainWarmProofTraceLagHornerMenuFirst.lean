import Uniform2754ChainWarmProofTraceLagHornerMenuCode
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
namespace Scalar
namespace Direct
namespace General

def stampCode (q : ℕ) (d : Fin 4) :=
  [254,126,62,30,14,6,2].map fun h =>
    (wordCode q d.val h,h,Wide.History2754.levels.filter (fun i => 0 < i ∧ i ≤ h))

abbrev attempt (q : ℕ) (d : Fin 4) (big far : Bool) :=
  stamps (program q d).first (stampOp q big d far)

theorem stampShape (q : ℕ) (d : Fin 4) (big far : Bool) :
    shape (attempt q d big far) 254 (stampCode q d) := by
  simp only [stampCode,List.map_cons,List.map_nil,shape,attempt,stamps,program]
  repeat' first | apply And.intro | exact wordEq q d.val _ (by decide) | decide +kernel

def offer (L B q : ℕ) (d : Fin 4) (big far : Bool) : Cost :=
  fun i b => fee L B (advanceCost q big (firstMenu d far i) b)

def stampValue (L B q : ℕ) (d : Fin 4) (big far : Bool) (start : ℕ → ℕ) :=
  schedule (offer L B q d big far) start (stampCode q d)

theorem stampReal (L B q : ℕ) (d : Fin 4) (big far : Bool) (w : Stream) (start : ℕ → ℕ)
    (hw : ∀ n,w n B = start n) :
    Realize L B (fun i => advanceCost q big (firstMenu d far i))
      (attempt q d big far) w 254 (stampValue L B q d big far start) := by
  refine compiled _ _ (fun _ _ => rfl) hw (fun _ => rfl) ?_ _ _ (stampShape ..)
  change (Wide.History2754.levels.filter (fun i => 0 < i ∧ i ≤ 0)) = ∅
  decide +kernel

theorem stampEq (L B q : ℕ) (d : Fin 4) (big far : Bool) (w : Stream) (start : ℕ → ℕ)
    (hw : ∀ n,w n B = start n) (k n : ℕ) (hn : n ≤ 28) :
    programWord (attempt q d big far)
        (fun i => transfer L (advanceCost q big (firstMenu d far i))) w 521 254 k n B =
      stampValue L B q d big far start n k := by
  rw [←tableEq]
  exact stampReal L B q d big far w start hw 521 k n (by omega)

#print axioms stampEq

def combinedPrice (L B q : ℕ) (d : Fin 4) (k : ℕ) (big : Bool) (start : ℕ → ℕ) (n : ℕ) :=
  let h := k * (2^(d.val+1)-2)
  let front := Second.need q (Ordinary2754.cap q) (28+d.val+1) 512 - h
  let far := 256-Wave.window q (Ordinary2754.cap q) (36-(28+d.val+1)) 256-q*2-h
  stampValue L B q d big false start n front + precision *
    (if n=0 then 0 else fee L B (advanceCost q big (anchor d) (n-1)) *
      stampValue L B q d big true start (n-1) far)

theorem projected (L B q : ℕ) (d : Fin 4) (k : ℕ) (v : Mask) (big : Bool) (start : ℕ → ℕ)
    (hw : ∀ n,frontLayer L q d v big n B = start n) (n : ℕ) (hn : n ≤ 28) :
    BatchMenu.front L q d k v big n B = combinedPrice L B q d k big start n := by
  simp only [BatchMenu.front,Pi.add_apply,BatchMenu.first,Bool.false_eq_true,if_false,if_true,
    times,combinedPrice]
  have eq : (program q d).depth = 521 := rfl
  rw [eq,stampEq L B q d big false _ start hw _ _ hn]
  cases n with
  | zero => rw [transfer,if_pos rfl]
  | succ n =>
    rw [transfer,if_neg (Nat.succ_ne_zero n),Nat.add_sub_cancel,stampEq L B q d big true _ start hw _ n (by omega)]
    rfl

#print axioms projected
