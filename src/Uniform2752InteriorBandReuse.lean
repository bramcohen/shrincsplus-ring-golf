import Uniform2752InteriorBandTableRead
import Uniform2752InteriorBandLaneTables
import Uniform2752InteriorBandLagRows

/-! Exact packed transport for the directional site prices.
See InteriorTransportReuse2752. -/
namespace Uniform2752InteriorBandRates
open Uniform2752InteriorBandTransport Uniform2752InteriorBandTransportCheck
open Uniform2752InteriorBandTransportCheckG Uniform2752InteriorBandLane
set_option autoImplicit false

theorem incoming_eq (v : List (List Nat)) (s b f : Nat) (z : Bool) :
    incoming v s b f z =
      let lagRow := fun n => if s < n then zero10 else take v b f (s-n)
      (if z then lagRow 9 else zero10) :: (List.range 10).map fun i => lagRow (10+i) := rfl

def reuse (v : List (List Nat)) (s b f : Nat) (z : Bool) : Nat :=
  let rows := incoming v s b f z
  early z rows + joint z (jointPrices z rows) +
    (List.range 6).foldl (fun sum k => sum + late k (Uniform2752InteriorBandTransport.sel
        (rows.getD (5+k) []))) 0

theorem reuse_eq (v : List (List Nat)) (s b f : Nat) (z : Bool) :
    reuse v s b f z = fast (if z then FG else FN) z (incoming v s b f z) := by
  simp only [reuse,fast,joint_eq,late_eq]
  cases z <;> rfl

#print axioms reuse_eq
end Uniform2752InteriorBandRates

namespace Uniform2752InteriorBandRates
open Uniform2752InteriorBandTransport Uniform2752InteriorBandTransportCheck
set_option autoImplicit false
set_option maxHeartbeats 1000000

private def priceAt (K : Consts) (I : Inputs) (s : Nat) (terminal : Bool) (amount : Nat) : Nat :=
  let b := basic I.u I.q s
  if b.1 = 0 then 0
  else
    let v := radd b (((if s ≥ 11 then I.e else 0) + (if 11 ≤ s ∧ s ≤ 14 ∧ I.u = 16 then 2 else 0) +
      (if terminal then 2 * I.e else 0)), 1)
    let v := if I.j + 10 ≤ s ∧ s ≤ I.j + 19 then radd v (I.direct.getD (s - I.j) (0, 1)) else v
    cdiv (K.u * (v.1 * K.alpha + amount * v.2)) (v.2 * K.alpha)

theorem siteT_eq (K : Consts) (I : Inputs) (v : List (List Nat)) (s b f : Nat) (z : Bool)
    (hn : I.tables false = FN) :
    siteT K I (bandTables I v) v s b f z = site K I v s b f z := by
  suffices eq : (if z = false ∧ 10 ≤ s ∧ s < 46 then
      Cache.charge (bandTables I v) v s b f else fast (I.tables z) z (incoming v s b f z))
      = fast (I.tables z) z (incoming v s b f z) from congrArg (priceAt K I s z) eq
  split
  · rename_i h
    obtain ⟨rfl,lo,hi⟩ := h
    rw [hn,Cache.charge_eq v b f hn lo hi]
  · rfl

private theorem ordinary_take (K : Consts) (I : Inputs) (v : List (List Nat))
    (s b f t : Nat) (hs : s < t+10) :
    site K I v s b f false = site K I (v.take t) s b f false := by
  suffices h : incoming v s b f false = incoming (v.take t) s b f false from
    congrArg (fun rows => priceAt K I s false (fast (I.tables false) false rows)) h
  simp only [incoming,Bool.false_eq_true,if_false,List.cons.injEq,true_and]
  apply List.map_congr_left
  intro i _
  unfold lag
  split
  · rfl
  have ht : s-(10+i) < t := by omega
  simp only [take,List.getD,List.getElem?_take,ht,if_true]

theorem perT_eq (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs)
    (v : List (List Nat)) (t : Nat) (hn : I.tables false = FN) :
    perT K P I (bandTables I v) v t = per K P I (v.take t) t := by
  have eq (f : Nat) :
      ((List.range ((if t < I.j then t+2 else min 46 (t+10))-t)).map fun i =>
        siteT K I (bandTables I v) v (t+i) (t/4) f false) =
      ((List.range ((if t < I.j then t+2 else min 46 (t+10))-t)).map fun i =>
        site K I (v.take t) (t+i) (t/4) f false) := by
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    rw [siteT_eq _ _ _ _ _ _ _ hn,ordinary_take _ _ _ _ _ _ t (by split at this <;> omega)]
  simp only [perT,per,eq]

theorem finishT_eq (K : Consts) (I : Inputs) (v : List (List Nat))
    (charges : List (List (Nat × Nat))) (hn : I.tables false = FN) :
    finishT K I (bandTables I v) v charges = finish K I v charges := by
  simp only [finishT,finish,siteT_eq _ _ _ _ _ _ _ hn]

#print axioms siteT_eq
#print axioms perT_eq
#print axioms finishT_eq
end Uniform2752InteriorBandRates
