import Uniform2754ChainRepairJoint
import Uniform2754TransitionOperator
import Alias29PinWideOffer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

open BlockCut BlockCut.Correction
open _root_.Uniform2754.Block
open _root_.Uniform2754.Transition (visitsBound uncovered started)
variable {H : Type} [Fintype H] [DecidableEq H] {a : H → Path} {w : Path} {r : H → Run}
    {q z : ℕ} {k : Fin 3} {x : _root_.Alias29.Digest.Ticket} {b : Sample H}

theorem wordSum (i : ℕ) (hi : i=7 ∨ i=8) (z : Fin (radix i)) :
    _root_.Uniform2754.Block.total (vec i z) = 12 := by
  rcases hi with rfl|rfl
  · exact (_root_.Alias29.Alphabet.middleOK z.val z.isLt).2.2.2.2
  exact (_root_.Alias29.Alphabet.lastOK z.val z.isLt).2.2.2.2

theorem exactHit {i : ℕ} (valid : ∀ j,(r j).valid) (v : H → Fin (radix i)) (t : Fin (radix i))
    (d : Fin 4) :
    hitDigit i (fun j => Choice.plain (r j)) v t d ↔
      exactAt r (fun j => vec i (v j)) (vec i t) d := by
  unfold hitDigit exactAt
  apply exists_congr
  intro j
  rw [paysAtom (r j) (valid j) d _ _ 1]
  have l : vec i t d ≤ cap i := Paths.bounded i t _
  simp only [Choice.run,offerAt]
  by_cases a : ((r j).atom 1).visit=d.val <;> by_cases b : Paths.select ((r j).atom 1) d <;>
    simp [a,b] <;> omega

theorem lossEq (i : Fin 11) (m : ∀ j,Models (a j) w (4*i.val) (r j))
    (e : Paired.Row H i) :
    loss a w i e = misses univ (exactAt r (fun j => vec i.val (e.1 j)) (vec i.val e.2)) := by
  ext d
  simp only [loss,misses,mem_filter,mem_univ,true_and,oneDigit a w i.val
    (r:=fun j => Choice.plain (r j)) (fun j => ⟨m j,trivial⟩) e.1 e.2 d,
    exactHit (r:=r) (fun j => (m j).1) e.1 e.2 d]

def blockRanks (b : Sample H) (x : _root_.Alias29.Digest.Ticket) (i : Fin 11) : Paired.Row H i :=
  ((ranks b x).1 i,(ranks b x).2 i)
theorem actualLoss (k : Fin 3) (b : Sample H) (x : _root_.Alias29.Digest.Ticket) (i : Fin 11) :
    (gaps k b x (4*i.val)).toFinset =
      loss (Event.path k ∘ b) (Event.path k x) i (blockRanks b x i) := by
  let a := Event.path k ∘ b
  let w := Event.path k x
  have m := lost a w i (blockRanks b x i) (ranks b x)
  have eq : put i (blockRanks b x i) (ranks b x) = ranks b x := by
    simp [put,blockRanks]
  rw [eq] at m
  ext d
  have dv : d ∈ ([0,1,2,3] : List (Fin 4)) := by fin_cases d <;> simp
  simp only [gaps,missing,List.mem_toFinset,List.mem_filter,dv,true_and,decide_eq_true_eq]
  exact Iff.of_eq (congrFun m d)

theorem visitMenu (i : Fin 11) (h : i.val=7 ∨ i.val=8)
    (m : ∀ j,Models (Event.path k (b j)) (Event.path k x) (4*i.val) (r j))
    (f : Mask → ℚ) :
    f (gaps k b x (4*i.val)).toFinset ≤
      _root_.Uniform2754.Transition.charge (uncovered r) (started r) f := by
  rw [actualLoss, lossEq i (a:=Event.path k ∘ b) (w:=Event.path k x) (r:=r) m]
  apply visitsBound
  intro j
  rw [wordSum i.val h,wordSum i.val h]

#print axioms actualLoss
#print axioms visitMenu
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair

