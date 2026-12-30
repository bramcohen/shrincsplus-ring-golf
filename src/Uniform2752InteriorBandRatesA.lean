import Uniform2752InteriorBandArgs93
import Uniform2752InteriorBandArgs87
import Uniform2752InteriorBandArgs82
import Uniform2752InteriorBandArgs77
import Uniform2752InteriorBandPrepared

/-! Forward evaluation using scalar price inputs. See InteriorDirectSlots2752.md. -/
namespace Uniform2752InteriorBandPrice
set_option autoImplicit false

def priceA (P : Consts) (g : Grouped) (y : List Nat) : List Nat × Nat :=
  match g with
  | .inl (n,u) =>
    if n = 93 then Form93.direct u P y else if n = 87 then Form87.direct u P y
    else if n = 82 then Form82.direct u P y else Form77.direct u P y
  | .inr r => price P (unpackT r) y

theorem priceA_eq : priceA = priceF := by
  funext P g y
  cases g <;> simp only [priceA,priceF,Form93.direct_eq,Form87.direct_eq,
    Form82.direct_eq,Form77.direct_eq]

end Uniform2752InteriorBandPrice
namespace Uniform2752InteriorBandRates
open Uniform2752InteriorBandPrice (Grouped mx priceA priceA_eq)
set_option autoImplicit false

def tenArgs (K : Uniform2752InteriorBandRates.Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (g : Grouped) (siteAt : Nat → Nat) :=
  let a := siteAt 0
  let b := siteAt 1
  let c := siteAt 2
  let d := siteAt 3
  let e := siteAt 4
  let f := siteAt 5
  let h := siteAt 6
  let i := siteAt 7
  let j := siteAt 8
  let k := siteAt 9
  let m := mx K.u
  let y := [m a,m b,m k,m (mx j k),m (mx i j),m (mx h i),m (mx f h),
    m (mx e f),m (mx d e),m (mx c d)]
  let r := priceA P g y
  let z := mx (mx (mx (mx (mx (mx (mx (mx (mx (mx 0 a) b) c) d) e) f) h) i) j) k
  (r.1,(r.2,z))

theorem tenArgs_eq : tenArgs = tenSite := by
  funext K P g siteAt
  simp only [tenArgs,tenSite,priceA_eq]

def argPer (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs) (D : Descriptor) (T : Tables) (sel : List (List Nat)) (t : Nat) :
    List (List Nat × (Nat × Nat)) :=
  let block := t / 4
  if t = I.j then List.replicate 8 (zero10, (K.cost, K.unit))
  else
    (rowFlags block).map fun flags =>
      let stop := if t < I.j then t + 2 else min 46 (t + 10)
      let v := (List.range (stop - t)).map fun i => preparedSite K I T sel (t + i) block flags
      if t < I.j then
        let count := (v.filter (· ≠ 0)).length
        let a := (if count = 2 then [K.alpha / 2, K.alpha / 2] else [0, if count = 0 then 0 else K.alpha]) ++
          List.replicate 8 0
        (a, (cdiv (vmax v * count * K.cost) K.unit, vmax v))
      else if t ≤ 35 then
        tenArgs K P (D (I.cover.getD t 0)) (fun i => preparedSite K I T sel (t+i) block flags)
      else
        (zero10, (complete K.cost K.unit (44 - t) (vmax (v.drop 2)) + cdiv ((v.take 2).foldl (· + ·) 0 * K.cost) K.unit,
          vmax v))

def slotA (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) (T : Tables) (sel : List (List Nat)) (t : Nat) :=
  if t < I.j then
    (rowFlags (t/4)).map fun f =>
      earlyPair K (preparedSite K I T sel (t+0) (t/4) f) (preparedSite K I T sel (t+1) (t/4) f)
  else argPer K P I D T sel t

def advanceA (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) (A : Forward) (t : Nat) : Forward :=
  let p := slotA K P I D (padded I A t) A.state.sel t
  let v := if t ≤ 35 then A.state.sel ++ [donors (p.map (·.1))] else A.state.sel
  let charges := A.state.charges ++ [p.map (·.2)]
  let T := if t ≤ 35 then pushN I A.tables v t else A.tables
  ⟨⟨v,charges⟩,T⟩

def forwardA (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) :=
  (List.range 44).foldl (advanceA K P I D) emptyForward

def ratesA (K : Consts) (P : Uniform2752InteriorBandPrice.Consts) (I : Inputs) (D : Descriptor) :=
  let A := forwardA K P I D
  finishFT K I A.tables A.state.sel A.state.charges

theorem ratesA_eq (K : Consts) (P : Uniform2752InteriorBandPrice.Consts)
    (I : Inputs) (D : Descriptor) : ratesA K P I D = ratesF K P I D := by
  have e : advanceA K P I D = advanceG K P I D := by
    funext A t
    simp only [advanceA,advanceG,slotA,slotG,argPer,guardPer,tenArgs_eq]
  rw [← ratesG_eq]
  simp only [ratesA,forwardA,ratesG,forwardG,e]

#print axioms ratesA_eq
end Uniform2752InteriorBandRates
