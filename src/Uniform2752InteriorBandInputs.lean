import Uniform2752InteriorBandProgram
import Uniform2752InteriorBandPlan
import Uniform2752InteriorBandPartition
import Uniform2752InteriorBandEnds
import Uniform2752InteriorBandAllowances
import Uniform2752InteriorBandWaveCoverage
import Uniform2752InteriorFoldBooks
import Uniform2752InteriorBandCoreCheck
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandTransportCheck
import Uniform2752InteriorBandTransportCheckG
import Uniform2752InteriorBandFirstTerms
import Uniform2752InteriorBandMatrix
import Uniform2752InteriorBandRates
import Uniform2752InteriorBands
import Alias29WaveNumbers
import Uniform2752InteriorBandInputsData

/-! The computed band inputs of docs/reduction/InteriorBandInputs2752.md: the
prices, the block sources and `matrixInputs k q c prev`, through `Option`, and
the checked evaluator `evalBand`. `ordinaryRows` is the q = 21 grid only. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Short2755.Primary.RootGame.Alias29.Contacts
noncomputable section
set_option autoImplicit false

def CK := Uniform2752InteriorBandCoreCheck.K
def MK : Uniform2752InteriorBandMatrix.Consts := ⟨2^88,16,32,3963617280⟩
def RK : Uniform2752InteriorBandRates.Consts := {}
def PK := Uniform2752InteriorBandTariffCheck.PK
def unitOf (k : Fin 3) := 16 * 2^k.val

def bandRateInputs (k : Fin 3) (q : ℕ) (c : Case) : Uniform2752InteriorBandRates.Inputs :=
  let (t,e,j) := c
  ⟨unitOf k, q, e, j, t, Sieve.Large.Direct.Frame.allowances t,
   Wave.coverage q Wave.cap28 (Wave.Books.uOf q) (Wave.Books.dOf q),
   Uniform2752InteriorBandTariff.tariff Uniform2752InteriorBandTariffCheck.TK q,
   fun guard => if guard then Uniform2752InteriorBandTransportCheckG.FG else Uniform2752InteriorBandTransportCheck.FN⟩

def cap (u b e : ℕ) : ℕ :=
  (if b < 9 then e else 33) + (if b = 0 ∧ u = 16 then 2 else 0)

def book (b : ℕ) := if b < 8 then min b 2 else 3
def sizeN (b : ℕ) := if b < 2 then 255 else if b < 8 then 1445 else 2025
def prior (b : ℕ) := if b = 0 then 33 else if b = 1 then 18 else 12
def post (b : ℕ) := if b = 0 then 18 else 12
def supp (xs : List ℕ) :=
  xs.zipIdx.foldl (fun s p => if p.1 = 0 then s else s + 2^p.2) (0 : ℕ)
def prof (b : ℕ) : Uniform2752InteriorBandCore.Profiles :=
  [Uniform2752InteriorBandCoreCheck.prof0, Uniform2752InteriorBandCoreCheck.prof1,
   Uniform2752InteriorBandCoreCheck.prof2, Uniform2752InteriorBandCoreCheck.prof3].getD (book b) []

def tab (b s d : ℕ) : Option Uniform2752InteriorBandCore.MaskTab :=
  Uniform2752InteriorBandCore.masks CK (prof b) ⟨sizeN b, Boundary.centers b, post b, s, d, 2^320⟩

def coreIn (b : ℕ) (xs : List ℕ) (r hi lo : ℕ) : Option Uniform2752InteriorBandCore.CoreIn := do
  let s := supp xs
  let tabs ← (List.range 5).mapM fun d =>
    if (r = 0 ∧ (d = 0 ∨ s.testBit (d-1) = true)) ∨ (r ≠ 0 ∧ d = r)
    then tab b s d else some []
  return ⟨Boundary.centers b, post b, xs, r, hi, lo, tabs⟩

def tailIn (b : ℕ) (xs : List ℕ) (r hi lo : ℕ) : Uniform2752InteriorBandCore.TailIn :=
  ⟨Boundary.centers b, Boundary.centers (b+1), prior b, post b, supp xs, r, hi, lo⟩

/-- The q = 21 ordinary grid (empty at other loads). -/
def ordinaryRows (q r a : ℕ) : List ℕ :=
  if q = 21 then (Uniform2752InteriorBandInputsData.ordinary21.getD r []).getD a [] else []

def terminalVec (g : ℕ) : Option Uniform2752InteriorBandValue.Vec :=
  if 18 ≤ g ∧ g ≤ 174 then some (Uniform2752InteriorBandInputsData.terminalTab.getD (g - 18) []) else none

def rows (q first : ℕ) (t : Bool) : List (ℕ × List ℕ) :=
  (List.range (2*q+5)).map fun r =>
    let x := (r*(r-1)*(r-2)*2^224 + 2048^3 - 1) / 2048^3
    (r, if t then [0, if first = 0 then x else 0, x*(2-first)]
        else ordinaryRows q r (min first 2))

def blockSrc (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ)
    (p : Uniform2752InteriorBandRates.Rates) (b : ℕ) : Option Uniform2752InteriorBandMatrix.BlockSrc := do
  let (t,e,j) := c
  let u := unitOf k
  let hi := cap u b e
  let lo := if prev = 0 then 0 else cap u b prev
  let i := 4*b
  let rel := min (4 : Int) (max (-1) ((j : Int) - (i : Int)))
  let fs := if b = 10 then [0,2,4,6] else List.range (2^(min 3 b))
  let flags ← fs.mapM fun f => do
    let xs := (((p.arrivals.getD (f/2) []).drop i).take 4)
    let slots := ((p.slots.drop i).take 4).map fun z =>
      let v := z.getD f (0,0)
      (⟨v.1,v.2⟩ : Uniform2752InteriorBandMatrix.Slot)
    let make := fun (r free : ℕ) => do
      let ci ← coreIn b xs r hi lo
      let cr ← Uniform2752InteriorBandCore.core CK ci
      return (⟨Boundary.centers b, Boundary.centers (b+1), decide (b=0),
        xs, slots, rel, decide (9 ≤ b), free, cr,
        Uniform2752InteriorBandCore.tail CK (tailIn b xs r hi lo)⟩ : Uniform2752InteriorBandMatrix.MatIn)
    let plain ← make 0 0
    let pieces ← (List.range 4).mapM fun a => do
      let d := i+a-j
      if 0 < d ∧ d ≤ (if t then 2 else 6) then
        let free ← make 0 (2^a)
        if xs.getD a 0 = 0 then return [(d,free)]
        else
          let forced ← make (a+1) 0
          return [(d,free),(d+6,forced)]
      else return []
    let v := p.front.getD f (0,0)
    let mix ← if b = j/4 then
        Uniform2752InteriorBandFirstTerms.firstTerms (rows q (7-k.val-j-1) t) ⟨v.1,v.2⟩ hi
          (Boundary.centers b) (min (prior b) 28)
      else some []
    return (⟨f,plain,pieces.flatten,mix⟩ : Uniform2752InteriorBandMatrix.FlagSrc)
  return ⟨decide (b=j/4),flags⟩

def matrixInputsWith (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) (p : Uniform2752InteriorBandRates.Rates) :
    Option Inputs := do
  let blocks ← (List.range 11).reverse.mapM (blockSrc k q c prev p)
  let a ← terminalVec (p.guard.getD 0 0)
  let z ← terminalVec (p.guard.getD 1 0)
  return ⟨CK.mass*(2^88)^4, 2^231, a, z, blocks.map (Uniform2752InteriorBandMatrix.toBlock MK),
          (List.range 29).map (Boundary.binomial (unitOf k) q)⟩

def matrixInputs (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) : Option Inputs :=
  matrixInputsWith k q c prev (Uniform2752InteriorBandRates.rates RK PK (bandRateInputs k q c))

def evalBand (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) : Option ℕ :=
  (matrixInputs k q c prev).bind Inputs.roundedValue

def matrixKernel : Fin 3 → ℕ → Case → ℕ → ℕ := fun k q c prev => (evalBand k q c prev).getD 0

def shard0210 : List (Case × ℕ) :=
  ((List.range 27).flatMap fun a =>
    let j := a+1
    let es := caps 21 (selected 0 21 false j)
    (es.zip (0 :: es)).map fun x => ((false,x.1,j),x.2)).take 100

end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
