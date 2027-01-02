import HeavyWordFront2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff

variable (v : Data) (k : Fin 3) (j : ℕ) (z : Fin 11) (l : Entry)
  (f a : Option (Fin 4))

def bill :=
  ∑ M : Words.Mask, Words.pay (inputs v k z) z l.fromState.2 l.fromState.1.val
    l.toState.1.val l.count.val f M * toll v j z l a M

theorem bill_nn : 0 ≤ bill v k j z l f a :=
  sum_nonneg fun _ _ => mul_nonneg (Words.pay_nn ..) (toll_nn ..)

def raw (b : Read.Word) :=
  let u := inputs v k z
  let c := l.fromState.1.val
  let h := l.toState.1.val
  let m := l.count.val
  let n := m-Words.compulsory f
  if Words.legal u c h m f then
    ∑ M : Words.Mask, ((u.slots l.fromState.2 - c).descFactorial n : ℚ) *
      ((Words.physicalWords (Words.strict z) (Words.starts u c m f) b h M : ℚ) /
        Words.denominator z (c+m) n) * toll v j z l a M
  else 0

theorem raw_bound (b : Read.Word) : raw v k j z l f a b ≤ bill v k j z l f a := by
  simp only [raw]
  split
  · rename_i ok
    exact sum_le_sum fun M _ =>
      mul_le_mul_of_nonneg_right (Words.pay_bound _ _ _ _ _ _ _ M b ok) (toll_nn ..)
  exact bill_nn ..

def modified :=
  ∑ i : Fin 4, (free v j (time z i) * bill v k j z l none (some i) +
    force v j (time z i) * bill v k j z l (some i) none)

theorem modified_nn : 0 ≤ modified v k j z l :=
  sum_nonneg fun _ _ => add_nonneg (mul_nonneg (free_nn ..) (bill_nn ..))
    (mul_nonneg (force_nn ..) (bill_nn ..))

theorem before (lt : z.val < (j+1)/4) : modified v k j z l = 0 := by
  refine sum_eq_zero fun i _ => ?_
  rw [(early v lt i).1,(early v lt i).2,zero_mul,zero_mul,zero_add]

def rates : Rates where
  plain z l := bill v k j z l none none
  change := modified v k j
  normal := normal v
  guard := v.guard
  hp _ _ := bill_nn ..
  hc _ _ := modified_nn ..
  hn := normal_nn v

#print axioms bill_nn
#print axioms raw_bound
#print axioms modified_nn
#print axioms before
end WordTariff
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
