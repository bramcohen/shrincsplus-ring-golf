import Alias29ContactsSigned
namespace Short2755.Primary.RootGame.Alias29.FastPairs
open Finset PhysicalRanks Contacts Contacts.Masks
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 12000

def twice (f : Bool → Int) := f true + f false
def bonus (q : Nat → Nat) (u v : Bool) (m : Mask) :=
  sideCount q (four u v m 1024) + sideCount q (four u v m 1025)
def fixedShape (q : Nat → Nat) (f : Nat → Nat → Int) :=
  twice fun u => twice fun v => twice fun s => twice fun t => twice fun l => twice fun r =>
    let m := shape s t l r
    sign4 s t l r * ((bonus q u v m : Int) * applyRow q f u v m)
def evalInner (f : Nat → Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => (multiplicity i : Int) * fixedShape (cell (aa i) (bb i) (cc i)) f + evalInner f i

theorem twice_sum (f : Bool → Int) : twice f = ∑ i, f i := by rw [Fintype.sum_bool,twice]
theorem innerPrefix (f : Nat → Nat → Int) (n : Nat) : evalInner f n =
    ∑ i ∈ range n, (multiplicity i : Int) * fixedShape (cell (aa i) (bb i) (cc i)) f := by
  induction n with
  | zero => simp [evalInner]
  | succ n ih => rw [evalInner,ih,sum_range_succ,add_comm]

theorem evalInnerAll (f : Nat → Nat → Int) : evalInner f 165 =
    ∑ r : Rank, fixedShape (measures r.1) f := by
  rewrite [innerPrefix,←Fin.sum_univ_eq_sum_range,Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [multiplicityEq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rfl

theorem innerSigned (f : Nat → Nat → Int) : (evalInner f 165 : ℚ) =
    ∑ i : Column, ∑ m : Mask, Masks.sign m * (((centerAt i m 1024 + centerAt i m 1025 : Nat) : ℚ) *
      (f (centerAt i m 0) (offAt i m) : ℚ)) := by
  rewrite [evalInnerAll,swapColumn]
  simp only [fixedShape,twice_sum,Int.cast_sum,Int.cast_mul]
  refine sum_congr rfl fun r _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rewrite [unpackMasks]
  simp_rw [signs]
  rfl
#print axioms innerSigned
end
end Short2755.Primary.RootGame.Alias29.FastPairs
