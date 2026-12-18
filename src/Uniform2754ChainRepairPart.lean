import Uniform2754ChainRepairPass
import Uniform2754ChainRepairWeave
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open Paths
def splitDraw (v w : DrawRanks n) : DrawRanks n :=
  (AnyCut.refresh 8 v.1 w.1,fun i => AnyCut.refresh 8 (v.2 i) (w.2 i))

theorem splitTwice (v w : DrawRanks n) : splitDraw (splitDraw v w) (splitDraw w v) = v := by
  simp only [splitDraw,revertRank]

theorem splitAvg (f : DrawRanks n → ℚ) :
    avg f=avg (fun v => avg (fun w => f (splitDraw v w))) := by
  let op (x : DrawRanks n × DrawRanks n) := (splitDraw x.1 x.2, splitDraw x.2 x.1)
  have p : Function.Involutive op := by
    intro x
    simp only [op,splitTwice]
  exact averagePass f op p

theorem partDigit (x y : Rank) (d : Fin 4) (l : s=28 ∨ s=32) :
    digit (AnyCut.refresh 8 x y) (s+d.val) = digit (if s=28 then x else y) (s+d.val) := by
  have u : (s+d.val)/4<11 := by omega
  simp only [digit,AnyCut.refresh,Equiv.apply_symm_apply,Paths.ordinary,dif_pos u]
  rcases l with rfl|rfl
  · rw [if_pos (by omega : (28+d.val)/4<8),if_pos rfl]
  · rw [if_neg (by omega : ¬(32+d.val)/4<8),if_neg (by decide : (32:ℕ)≠28)]

theorem partMenu (q z : ℕ) (v w : DrawRanks n) (A : Finset (Fin n))
    (Y : Wide.Repair.Offer (Fin n)) (l : s=28 ∨ s=32) :
    menu q z s (splitDraw v w) A Y=menu q z s (if s=28 then v else w) A Y := by
  have eq (r : Fin n → Run) :
      holes s (splitDraw v w) A r=holes s (if s=28 then v else w) A r := by
    unfold holes
    apply List.filter_congr
    intro d _
    simp only [splitDraw,partDigit _ _ d l]
    split <;> rfl
  unfold menu
  simp_rw [eq]

theorem part28 (q z : ℕ) (v w : DrawRanks n) (A : Finset (Fin n))
    (Y : Wide.Repair.Offer (Fin n)) : menu q z 28 (splitDraw v w) A Y=menu q z 28 v A Y :=
  partMenu q z v w A Y (Or.inl rfl)

theorem part32 (q z : ℕ) (v w : DrawRanks n) (A : Finset (Fin n))
    (Y : Wide.Repair.Offer (Fin n)) : menu q z 32 (splitDraw v w) A Y=menu q z 32 w A Y :=
  partMenu q z v w A Y (Or.inr rfl)
#print axioms part32
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

