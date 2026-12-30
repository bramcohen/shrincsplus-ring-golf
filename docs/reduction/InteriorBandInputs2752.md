# Computed inputs for J3

At main 8e64ead2d use the namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands, open Short2755.Primary.RootGame.Alias29.Contacts, and use noncomputable section. This is a transcription specification. Expand the short module names below by prefixing Uniform2752InteriorBand (including CoreCheck, TariffCheck, TransportCheck and TransportCheckG). FirstTerms is the FirstTerms file. Import Program, Assembly, Plan, Ends, Allowances, WaveCoverage and Uniform2752InteriorFoldBooks as well. The only extra data functions below are ordinaryRows and terminalVec, defined by the table recipes below.

## Prices and block dimensions

```lean
def CK := CoreCheck.K
def MK : Matrix.Consts := ⟨2^88,16,32,3963617280⟩
def RK : Rates.Consts := {}
def PK := TariffCheck.PK
def unitOf (k : Fin 3) := 16 * 2^k.val

def bandRateInputs (k : Fin 3) (q : ℕ) (c : Case) : Rates.Inputs :=
  let (t,e,j) := c
  ⟨unitOf k, q, e, j, t, Sieve.Large.Direct.Frame.allowances t,
   Wave.coverage q Wave.cap28 (Wave.Books.uOf q) (Wave.Books.dOf q),
   Tariff.tariff TariffCheck.TK q,
   fun guard => if guard then TransportCheckG.FG else TransportCheck.FN⟩

def cap (u b e : ℕ) : ℕ :=
  (if b < 9 then e else 33) + (if b = 0 ∧ u = 16 then 2 else 0)

def book (b : ℕ) := if b < 8 then min b 2 else 3
def sizeN (b : ℕ) := if b < 2 then 255 else if b < 8 then 1445 else 2025
def prior (b : ℕ) := if b = 0 then 33 else if b = 1 then 18 else 12
def post (b : ℕ) := if b = 0 then 18 else 12
def supp (xs : List ℕ) :=
  xs.zipIdx.foldl (fun s p => if p.1 = 0 then s else s + 2^p.2) (0 : ℕ)
def prof (b : ℕ) : Core.Profiles :=
  [CoreCheck.prof0,CoreCheck.prof1,CoreCheck.prof2,CoreCheck.prof3].getD (book b) []

def tab (b s d : ℕ) : Option Core.MaskTab :=
  Core.masks CK (prof b) ⟨sizeN b, Boundary.centers b, post b, s, d, 2^320⟩

def coreIn (b : ℕ) (xs : List ℕ) (r hi lo : ℕ) : Option Core.CoreIn := do
  let s := supp xs
  let tabs ← (List.range 5).mapM fun d =>
    if (r = 0 ∧ (d = 0 ∨ s.testBit (d-1) = true)) ∨ (r ≠ 0 ∧ d = r)
    then tab b s d else some []
  return ⟨Boundary.centers b, post b, xs, r, hi, lo, tabs⟩

def tailIn (b : ℕ) (xs : List ℕ) (r hi lo : ℕ) : Core.TailIn :=
  ⟨Boundary.centers b, Boundary.centers (b+1), prior b, post b, supp xs, r, hi, lo⟩
```

The encoded force r is zero for plain and free, a+1 for forced day a. Keep the five positions in tabs because Core.cell indexes by the encoded force. Share tab by (book b,s,d) within the shard. CK.u, MK.u and RK.u stay 32 even at k=0. Only the band u varies.

## Block source and evaluator

```lean
def rows (q first : ℕ) (t : Bool) : List (ℕ × List ℕ) :=
  (List.range (2*q+5)).map fun r =>
    let x := (r*(r-1)*(r-2)*2^224 + 2048^3 - 1) / 2048^3
    (r, if t then [0, if first = 0 then x else 0, x*(2-first)]
        else ordinaryRows q r (min first 2))

def blockSrc (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ)
    (p : Rates.Rates) (b : ℕ) : Option Matrix.BlockSrc := do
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
      (⟨v.1,v.2⟩ : Matrix.Slot)
    let make := fun (r free : ℕ) => do
      let ci ← coreIn b xs r hi lo
      let cr ← Core.core CK ci
      return (⟨Boundary.centers b, Boundary.centers (b+1), decide (b=0),
        xs, slots, rel, decide (9 ≤ b), free, cr,
        Core.tail CK (tailIn b xs r hi lo)⟩ : Matrix.MatIn)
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
        FirstTerms.firstTerms (rows q (7-k.val-j-1) t) ⟨v.1,v.2⟩ hi
          (Boundary.centers b) (min (prior b) 28)
      else some []
    return (⟨f,plain,pieces.flatten,mix⟩ : Matrix.FlagSrc)
  return ⟨decide (b=j/4),flags⟩

def matrixInputs (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) : Option Inputs := do
  let p := Rates.rates RK PK (bandRateInputs k q c)
  let blocks ← (List.range 11).reverse.mapM (blockSrc k q c prev p)
  let a ← terminalVec (p.guard.getD 0 0)
  let z ← terminalVec (p.guard.getD 1 0)
  return ⟨CK.mass*(2^88)^4, 2^231, a, z, blocks.map (Matrix.toBlock MK),
          (List.range 29).map (Boundary.binomial (unitOf k) q)⟩

def evalBand (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) :=
  (matrixInputs k q c prev).bind Inputs.roundedValue
def matrixKernel : Kernel := fun k q c prev => (evalBand k q c prev).getD 0
```

Use the checked Option path for shard sums. Prove success before projecting to the total Kernel. This propagates failures in masks, core and firstTerms as well as Value.value. Check tailExact separately for the divisibility obligation.

The shared data for ordinaryRows q r a is list(T.grid.table(q,False,False)[r][a]) in Uniform2754WorkerThreeInteriorCheap.py with T its imported BandTicks module. Use the full grid including extra samples. The triple formula is EarlySieve.upper. The first nonzero basic slot is 7−k.val since u·2^s first exceeds 1024 there. For terminalVec g use some (list(Cheap.terminal(g,False))) for 18 through 174 and none otherwise, entries as Nat pairs. These are shared table inputs, with separate certification obligations. For a timing run on q=21 only the q=21 grid is needed. The fixture uses the triple formula alone.

## Exact shard order

```lean
def shard0210 : List (Case × ℕ) :=
  ((List.range 27).flatMap fun a =>
    let j := a+1
    let es := caps 21 (selected 0 21 false j)
    (es.zip (0 :: es)).map fun x => ((false,x.1,j),x.2)).take 100
```

This follows Frozen.groups then increasing caps, with predecessor reset at each date. All 100 belong to false. The counts for j from 1 through 21 are [2,3,3,3,5,6,6,6,6,6,6,5,5,5,5,5,5,5,5,5,3]. The final entry is ((false,4,21),2), followed on shard 1 by ((false,8,21),4). Python selected(False) counted 241 entries for the pair.

## Literal comparison and a terminal discrepancy

I parsed MatrixCheck's literal definitions and compared the construction against Fold at (k,q,t,e,j,prev) = (0,4,true,4,5,0). All 11 blocks matched including flag order, slot pairs, sites, local keys, relative offsets, free masks, first terms and all 39 referenced core and tail tables in Fold grouping. Core.tail emits singleton monomials. To compare with the fixture sum by (c,h,tag,m) preserving first occurrence, as Fold.tail does. Matrix.tailParts distributes over that grouping by linearity in the coefficients and gather adds equal destinations. The initial 29 entries match too.

| Terminal source at guards 19 and 36 | Fold numerator |
| --- | ---: |
| Fold.terminal, both literal vectors matched | 11563377740693701422995 |
| Cheap.terminal(g,False), strict growth in §3.1 | 10831328076850225188022 |

Use the first row only for reproducing MatrixCheck.value_eq. The second uses identical triple mixing and changes the terminal vectors. This was a Python check of the recipes against the fixture, with no Lean build or kernel timing.

## Which terminal pays J3

**Use Cheap.terminal(g,False) for J3. The 2,224,520,771-tick allowance stands.** It is a sum of pooled upper bounds. In Uniform2754WorkerThreeInteriorCheap.py the affine profile is Profile(20,False,2224525675). Its value function passes profile.private to terminal at both guards. Uniform2754WorkerThreeSplitAudit2752.py, affine_rows, pools these affine numerators by width and load before applying one ceiling per pair. I compared the first 25 rows of the [SplitAudit table](Uniform2754WorkerThreeSplitAudit2752.md) to §4.4 of [InteriorJointClosure](InteriorJointClosure2752.md). All 75 entries agree. Their sum is 2,220,768,243. Adding the 3,752,528 spill gives the stated allowance. The 4,904 saving against 2,224,525,675 comes from pooling. The benchmark still has to establish the 75 inequalities for the unpacked kernel.

I also replayed **all selected bands of (16,4)** in Python, holding Cheap.blend and the selected predecessors fixed. For each numerator sum S I computed ceil(J.weights()[16,4] × S / (16^4 × 2^200)).

| Evaluator and terminal | S | Ticks |
|---|---:|---:|
| Fold.value with legacy Fold.terminal | 14930709677604882407364006 | 3,172 |
| Fold.value with strict Cheap.terminal(g,False) | 13961085326280090662392264 | 2,966 |
| Cheap.value with affine profile | 13963018984659526964262015 | 2,967 |

The legacy choice already exceeds cs75 0 4 by 205 ticks. The strict unpacked evaluation fits with one tick left. Keep 2,967 as this pair's allowance.
