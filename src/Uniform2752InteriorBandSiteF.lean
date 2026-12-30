import Uniform2752InteriorBandScalar
import Uniform2752InteriorBandFirstLag
import Uniform2752InteriorBandTableEval

/-! Ordinary site specialization. See InteriorSlotCost2752.md. -/
namespace Uniform2752InteriorBandRates
open Uniform2752InteriorBandTransport
set_option autoImplicit false

def siteF (K : Consts) (I : Inputs) (T : Tables) (v : List (List Nat)) (s b f : Nat) :=
  let base := basic I.u I.q s
  if base.1 = 0 then 0
  else
    let a := radd base (((if s ≥ 11 then I.e else 0) +
      (if 11 ≤ s ∧ s ≤ 14 ∧ I.u = 16 then 2 else 0) + 0),1)
    let a := if I.j + 10 ≤ s ∧ s ≤ I.j + 19 then radd a (I.direct.getD (s-I.j) (0,1)) else a
    let m := if s < 10 then 0 else if s < 46 then Cache.scalar T v s b f else
      fast (I.tables false) false (zero10 :: (List.range 10).map fun i =>
        if s < 10+i then zero10 else take v b f (s-(10+i)))
    cdiv (K.u * (a.1 * K.alpha + m * a.2)) (a.2 * K.alpha)

theorem siteF_eq (K : Consts) (I : Inputs) (T : Tables) (v : List (List Nat)) (s b f : Nat) :
    siteF K I T v s b f = siteT K I T v s b f false := by
  by_cases h : s < 10
  · have hn : ¬10 ≤ s := by omega
    simp only [siteF,siteT,h,hn,Bool.false_eq_true,if_true,if_false,false_and,true_and,
      belowLag _ _ _ _ _ h]
  · have hn : 10 ≤ s := by omega
    by_cases hs : s < 46
    · simp only [siteF,siteT,h,hn,hs,Bool.false_eq_true,if_true,if_false,true_and,Cache.scalar_eq T v s b f hs]
    simp only [siteF,siteT,h,hn,hs,Bool.false_eq_true,if_false,true_and]

#print axioms siteF_eq
end Uniform2752InteriorBandRates
