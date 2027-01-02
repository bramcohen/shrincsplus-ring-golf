import Uniform2752InteriorJointFirstDispatch
import Uniform2752InteriorJointCross
import Uniform2752InteriorJointRankAtoms
import Uniform2752InteriorJointTailLaw
import Uniform2752InteriorJointTailExact
import Uniform2752InteriorJointWeightScale
import Uniform2752InteriorJointCoreEmit
import Uniform2752InteriorBandRates
import Uniform2752InteriorBandTariffCheck
import Uniform2752InteriorBandTransportCheck
import Uniform2752InteriorBandTransportCheckG
import Uniform2752InteriorBandAllowances
import Uniform2752InteriorBandWaveCoverage
import Uniform2752InteriorFoldBooks

/-!
Canonical `jointLedgers : Ledgers`, `jointWeight`, `aCore`, `tailQuiet`,
`tailLoud`, `tailTotal`, `upperPair`, and `canonicalNeeds` shared between the
analytical `M13`–`M16` closure (`LedgerTests jointLedgers`) and the 75-pair
numerical book checks (`BookTests (Dated.kernel (supplyOf jointLedgers))`).
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Boundary
open Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Uniform2752InteriorBandSieveUpperRef
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 24000
noncomputable section

/-! ### 1. Global Fold Constants & Book Geometry -/

def coreK : Uniform2752InteriorBandCore.Consts :=
  ⟨14, 360360, 1742594033425311077588470333440, 32, 431, 5, 16,
   14753210815153767444434454405483164890390390139623369557372971101225300985693582981174335816399764261768769100922477572364894148440883200,
   2048⟩

/-- `F.W.LAW = 2^320` (`= F.R.MASS / F.R.DEN = coreK.mass / (3963617280 * coreK.den)`). -/
def lawMass : ℕ := 2 ^ 320

/-- Scalar room for the packing guard under the `2^18` site cap. -/
theorem corePackingBudget :
    297 * coreK.den * lawMass + (5 * 4 * 17) * coreK.den * 8192 ^ 4 < 2 ^ coreK.field := by
  decide +kernel

#print axioms corePackingBudget

/-- `F.DEN = F.MASS * (2^88)^4 = coreK.mass * (2^88)^4`. -/
def foldDen : ℕ := coreK.mass * (2 ^ 88) ^ 4

/-- Representative block index for the four distinct `(Paths.radix, Paths.lookup)` books:
    `0` (`255, top`), `1` (`255, second`), `2` (`1445, middle`, blocks `2..7`), and
    `8` (`2025, last`, blocks `8..10`). Using `8` rather than Python enum `3` preserves
    both `Paths.radix` and `Paths.lookup` at blocks `8..10`. -/
def bookOf (b : ℕ) : ℕ :=
  if b = 0 then 0 else if b = 1 then 1 else if b < 8 then 2 else 8

theorem bookOf_radix_eq (b : ℕ) :
    Short2755.Primary.RootGame.Alias29.Paths.radix (bookOf b) =
    Short2755.Primary.RootGame.Alias29.Paths.radix b := by
  by_cases h0 : b = 0
  · subst h0; rfl
  · by_cases h1 : b = 1
    · subst h1; rfl
    · by_cases h8 : b < 8
      · have h2 : ¬ b < 2 := by omega
        simp [bookOf, Short2755.Primary.RootGame.Alias29.Paths.radix, h0, h1, h2, h8]
      · have h2 : ¬ b < 2 := by omega
        simp [bookOf, Short2755.Primary.RootGame.Alias29.Paths.radix, h0, h1, h2, h8]

theorem bookOf_lookup_eq (b : ℕ) :
    Short2755.Primary.RootGame.Alias29.Paths.lookup (bookOf b) =
    Short2755.Primary.RootGame.Alias29.Paths.lookup b := by
  by_cases h0 : b = 0
  · subst h0; rfl
  · by_cases h1 : b = 1
    · subst h1; rfl
    · by_cases h8 : b < 8
      · simp [bookOf, Short2755.Primary.RootGame.Alias29.Paths.lookup, h0, h1, h8]
      · simp [bookOf, Short2755.Primary.RootGame.Alias29.Paths.lookup, h0, h1, h8]

/-- `Fold.limits(book)[0] = CENTERS[b]` (`29` at `b = 0`, `7` at `b = 1`, `4` at `b ≥ 2`). -/
def bookK (b : ℕ) : ℕ := Boundary.centers b

/-- `Fold.limits(book)[1] = CENTERS[b + 1]` (`7` at `b = 0`, `4` at `b ≥ 1`). -/
def bookL (b : ℕ) : ℕ := Boundary.centers (b + 1)

/-- `W.sizes(book)[1]` (`33` at `b = 0`, `18` at `b = 1`, `12` at `b ≥ 2`). -/
def bookBefore (b : ℕ) : ℕ := if b = 0 then 33 else if b = 1 then 18 else 12

/-- `W.sizes(book)[2]` (`18` at `b = 0`, `12` at `b ≥ 1`). -/
def bookAfter (b : ℕ) : ℕ := if b = 0 then 18 else 12

def bookProfiles (book : ℕ) : Uniform2752InteriorBandCore.Profiles :=
  Uniform2752InteriorBandCore.Exact.groups
    (fun _ => List.finRange (Short2755.Primary.RootGame.Alias29.Paths.radix book))
    (fun i a => Uniform2752InteriorBandCore.Exact.profile
      (Uniform2752InteriorBandCore.Exact.rankToken book a) 1 i)

def supportBits (sites : List ℕ) : ℕ :=
  (List.range 4).foldl (fun s i => if sites.getD i 0 ≠ 0 then s + 2 ^ i else s) 0

def transportTabs : Bool → Uniform2752InteriorBandTransport.Fast
  | false => Uniform2752InteriorBandTransportCheck.FN
  | true  => Uniform2752InteriorBandTransportCheckG.FG

def bandRatesInputs (k : Fin 3) (q : ℕ) (c : Case) : Uniform2752InteriorBandRates.Inputs where
  u := 16 * 2 ^ k.val
  q := q
  e := c.2.1
  j := c.2.2
  triple := c.1
  direct := Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame.allowances c.1
  cover := Short2755.Primary.RootGame.Alias29.Contacts.Wave.coverage q
    Short2755.Primary.RootGame.Alias29.Contacts.Wave.Cyclic.cap28
    (Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.uOf q)
    (Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.dOf q)
  tariffOf := Uniform2752InteriorBandTariff.tariff Uniform2752InteriorBandTariffCheck.TK q
  tables := transportTabs

def bandRates (k : Fin 3) (q : ℕ) (c : Case) : Uniform2752InteriorBandRates.Rates :=
  Uniform2752InteriorBandRates.rates {} Uniform2752InteriorBandTariffCheck.PK
    (bandRatesInputs k q c)

/-! ### 2. Canonical `buildMatIn` and `jointLedgers : Ledgers` -/

def blockSites (R : Uniform2752InteriorBandRates.Rates) (b f : ℕ) : List ℕ :=
  (List.range 4).map fun l => (R.arrivals.getD (f / 2) []).getD (4 * b + l) 0

def blockSlots (R : Uniform2752InteriorBandRates.Rates) (b f : ℕ) :
    List Uniform2752InteriorBandMatrix.Slot :=
  (List.range 4).map fun l =>
    let sc := (R.slots.getD (4 * b + l) []).getD f (0, 0)
    Uniform2752InteriorBandMatrix.Slot.mk sc.1 sc.2

def buildMaskIn (b sup d : ℕ) : Uniform2752InteriorBandCore.MaskIn :=
  ⟨Short2755.Primary.RootGame.Alias29.Paths.radix (bookOf b),
   bookK b, bookAfter b, sup, d, lawMass⟩

def buildTailIn (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) (b f force : ℕ) :
    Uniform2752InteriorBandCore.TailIn :=
  let sites := blockSites R b f
  let sup := supportBits sites
  let hi := exitCap k c b
  let lo := if prev = 0 then 0 else exitCap k (c.1, prev, c.2.2) b
  ⟨bookK b, bookL b, bookBefore b, bookAfter b, sup, force, hi, lo⟩

def buildMaskTabs (b force : ℕ) (sites : List ℕ) : List Uniform2752InteriorBandCore.MaskTab :=
  let sup := supportBits sites
  let mkTab := fun d =>
    (Uniform2752InteriorBandCore.masks coreK (bookProfiles (bookOf b)) (buildMaskIn b sup d)).getD []
  if force ≠ 0 then
    (List.range 5).map fun d => if d = force then mkTab force else []
  else
    mkTab 0 :: (List.range 4).map fun i => if sites.getD i 0 ≠ 0 then mkTab (i + 1) else []

def buildCoreIn (b force hi lo : ℕ) (sites : List ℕ) : Uniform2752InteriorBandCore.CoreIn :=
  ⟨bookK b, bookAfter b, sites, force, hi, lo, buildMaskTabs b force sites⟩

def buildMatIn (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) (b f force free : ℕ) :
    Uniform2752InteriorBandMatrix.MatIn :=
  let sites := blockSites R b f
  let slots := blockSlots R b f
  let hi := exitCap k c b
  let lo := if prev = 0 then 0 else exitCap k (c.1, prev, c.2.2) b
  let core := (Uniform2752InteriorBandCore.core coreK (buildCoreIn b force hi lo sites)).getD []
  let tail := Uniform2752InteriorBandCore.tail coreK (buildTailIn k c prev R b f force)
  { k := bookK b
    l := bookL b
    book0 := decide (b = 0)
    sites := sites
    slots := slots
    rel := min 4 (max (-1) ((c.2.2 : Int) - 4 * (b : Int)))
    last := decide (9 ≤ b)
    free := free
    core := core
    tail := tail }

def jointLedgers : Ledgers := fun k q c prev =>
  let R := bandRates k q c
  { den := foldDen
    rate := fun f => (max 1 (R.guard.getD ((f % 8) / 4) 1) : ℚ)
    pos := fun _ => by positivity
    menu := fun f =>
      let p := R.front.getD f (0, 0)
      { front := ⟨p.1, p.2⟩
        cap := exitCap k c (c.2.2 / 4)
        first := 6 - k.val - c.2.2
        triple := c.1
        K := Short2755.Primary.RootGame.Alias29.Contacts.Wave.Books.capsOf q }
    ops := fun b f =>
      let sites := blockSites R b f
      { f := f
        plain := buildMatIn k c prev R b f 0 0
        free := fun l => buildMatIn k c prev R b f 0 (2 ^ l)
        forced := fun l =>
          if sites.getD l 0 ≠ 0 then some (buildMatIn k c prev R b f (l + 1) 0) else none
        mix := [] } }

theorem jointLedgers_rate_pos (k : Fin 3) (q : ℕ) (c : Case) (prev f : ℕ) :
    0 < (jointLedgers k q c prev).rate f := by
  unfold jointLedgers
  dsimp only []
  positivity

/-! ### 3. Mode Decode, `aCore`, `tailRowsAt`, and `tailTotal` -/

/-- `(force, free)` parameters of `buildMatIn` for `mode = opMode c.2.2 b d ∈ 0..12`. -/
def modeForceFree (j b mode : ℕ) : ℕ × ℕ :=
  if mode = 0 then (0, 0)
  else if mode ≤ 6 then
    if (j + mode) / 4 = b then (0, 2 ^ ((j + mode) % 4)) else (0, 0)
  else if mode ≤ 12 then
    if (j + mode - 6) / 4 = b then (((j + mode - 6) % 4) + 1, 0) else (0, 0)
  else (0, 0)

theorem modeForceFree_fst_le (j b mode : ℕ) : (modeForceFree j b mode).1 ≤ 4 := by
  unfold modeForceFree
  split_ifs
  all_goals omega

def opMatIn (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) (b f mode : ℕ) :
    Uniform2752InteriorBandMatrix.MatIn :=
  let ff := modeForceFree c.2.2 b mode
  buildMatIn k c prev R b f ff.1 ff.2

def opTailIn (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) (b f mode : ℕ) :
    Uniform2752InteriorBandCore.TailIn :=
  let ff := modeForceFree c.2.2 b mode
  buildTailIn k c prev R b f ff.1

/-- The `coreParts` slice of `Gather.parts Dated.mk M n` at compressed entering index `n`. -/
def coreEntries (M : Uniform2752InteriorBandMatrix.MatIn) (n : ℕ) : List Entry :=
  ((M.core.flatMap (Uniform2752InteriorBandMatrix.coreParts Dated.mk M)).filter
    (fun p => p.1 == n)).map Prod.snd

/-- `aCore M n j m`: the core fee allowance (`tail = 0`) at `(n, j, m)`. -/
def aCore (M : Uniform2752InteriorBandMatrix.MatIn) (n j : ℕ) (m : Bool) : Allowance :=
  if n < Gather.size M ∧ j ≤ M.l then
    Bands.fees foldDen j m (coreEntries M n)
  else ⟨0, 0, 0⟩

def tailPoly0 (T : Uniform2752InteriorBandCore.TailIn) : List ℕ :=
  if T.force ≠ 0 then
    Uniform2752InteriorBandCore.step [1] (16 - 2 * 2 ^ (T.force - 1)) (2 * 2 ^ (T.force - 1))
  else [1]

def tailPolyC (T : Uniform2752InteriorBandCore.TailIn) : ℕ → List ℕ
  | 0 => tailPoly0 T
  | c + 1 => Uniform2752InteriorBandCore.step (tailPolyC T c) 15 1

/-- The `c = c_in` slice of `Core.tail coreK T`. -/
def tailRowsAt (T : Uniform2752InteriorBandCore.TailIn) (c_in : ℕ) :
    List Uniform2752InteriorBandMatrix.TailRow :=
  if min (T.before + 1) 29 ≤ c_in then []
  else
    let forced := if T.force ≠ 0 then 1 else 0
    let zz := (List.range 4).foldl (fun s i => if T.support.testBit i then s + 2 * 2 ^ i else s) 0
    let xx := 16 * (List.range 4).countP (fun i => T.support.testBit i) - zz
    let ms := if T.support ≠ 0 then 15 - forced else 1
    ((List.range ms).foldl
      (fun (a : List Uniform2752InteriorBandMatrix.TailRow × List ℕ) m =>
        (a.1 ++ Uniform2752InteriorBandCore.tailCell coreK T forced c_in m a.2,
         Uniform2752InteriorBandCore.step a.2 xx zz))
      ([], tailPolyC T c_in)).1

def tailEntriesAt (M : Uniform2752InteriorBandMatrix.MatIn)
    (T : Uniform2752InteriorBandCore.TailIn) (c_in : ℕ) : List Entry :=
  let cap := M.slots.foldl (fun p s => p * max Dated.mk.cost s.fee) 1
  ((tailRowsAt T c_in).flatMap
    (Uniform2752InteriorBandMatrix.tailParts Dated.mk M cap)).map Prod.snd

/-- `tailTotal b M T c_in j m`: the `c = c_in` summand of `(Dated.rawFee foldDen j m M n).tail`
    where `n = Boundary.index b c_in = min c_in T.k`. -/
def tailTotal (b : ℕ) (M : Uniform2752InteriorBandMatrix.MatIn)
    (T : Uniform2752InteriorBandCore.TailIn) (c_in j : ℕ) (m : Bool) : ℚ :=
  if Boundary.index b c_in < Gather.size M ∧ j ≤ M.l then
    (Bands.fees foldDen j m (tailEntriesAt M T c_in)).tail
  else 0

/-! ### 4. Closed-Form `rawStep`, `tailQuiet`, `tailLoud`, `canonicalNeeds`, and `jointWeight` -/

/-- Exact uncompressed word-law atoms at `(b, sup, force, c_in, m_arr)`. -/
def blockAtoms (b sup force c_in m_arr : ℕ) :
    List Uniform2752InteriorBandCore.Exact.Atom :=
  let book := bookOf b
  let M_in := buildMaskIn b sup force
  (List.finRange (Short2755.Primary.RootGame.Alias29.Paths.radix book)).flatMap fun a =>
    Uniform2752InteriorBandCore.Exact.block M_in
      (Uniform2752InteriorBandCore.Exact.rankToken book a) 1 c_in m_arr

/-- Canonical tail atoms agree with the atoms at the physical block. -/
theorem blockAtoms_at_block (b sup force c_in m_arr : ℕ) :
    blockAtoms b sup force c_in m_arr =
      (List.finRange (Short2755.Primary.RootGame.Alias29.Paths.radix b)).flatMap
        (fun a => Uniform2752InteriorBandCore.Exact.block (buildMaskIn b sup force)
          (Uniform2752InteriorBandCore.Exact.rankToken b a) 1 c_in m_arr) :=
  Uniform2752InteriorBandCore.Exact.rankToken_flatMap_congr (bookOf_radix_eq b)
    (bookOf_lookup_eq b)
    (fun t => Uniform2752InteriorBandCore.Exact.block (buildMaskIn b sup force) t 1 c_in m_arr)

#print axioms blockAtoms_at_block

/-- Each eligible mask materializes its ideal rank table successfully. -/
theorem buildMaskIn_mask_eq (b sup d : ℕ) (hd : d ≤ 4) :
    Uniform2752InteriorBandCore.masks coreK (bookProfiles (bookOf b)) (buildMaskIn b sup d) =
      some (Uniform2752InteriorBandCore.Exact.ideal coreK (buildMaskIn b sup d)
        (fun c m => Uniform2752InteriorBandCore.Exact.trim (bookAfter b) (blockAtoms b sup d c m))) := by
  apply Uniform2752InteriorBandCore.Exact.rankTable (bookOf b) coreK (buildMaskIn b sup d) rfl
  · change 0 < bookK b
    unfold bookK Boundary.centers
    split_ifs <;> decide
  · change 0 < (if sup ≠ 0 then 5 else 1)
    split_ifs <;> decide
  · change 0 < bookAfter b
    unfold bookAfter
    split_ifs <;> decide
  · exact hd

#print axioms modeForceFree_fst_le
#print axioms buildMaskIn_mask_eq

private theorem maskRoundingBudget : ∀ i : Fin 5,
    4 ^ i.val * 2 ^ 320 ≤ (4096 ^ i.val * Uniform2752InteriorBandCore.fact i.val) *
      Uniform2752InteriorBandValue.cdiv (2 ^ 320) (1024 ^ i.val * Uniform2752InteriorBandCore.fact i.val) := by
  decide +kernel

private theorem maskFact_pos : ∀ i : Fin 5, 0 < Uniform2752InteriorBandCore.fact i.val := by
  decide +kernel

/-- Scalar bound for a canonical mask field sum at a single table index. -/
theorem canonicalMaskPrice_bound (b sup force c i h : ℕ) (hf : force ≤ 4) (hi : i < 5) :
    let M := buildMaskIn b sup force
    let xs := Uniform2752InteriorBandCore.Exact.trim M.after (blockAtoms b sup force c i)
    (Uniform2752InteriorBandCore.Exact.price coreK M c i
      (Uniform2752InteriorBandCore.Exact.tab
        (Uniform2752InteriorBandCore.Exact.mass (Uniform2752InteriorBandCore.Exact.counts h xs) 15))).2 ≤
      Uniform2752InteriorBandValue.cdiv (2 ^ 320) (1024 ^ i * Uniform2752InteriorBandCore.fact i) + 16 := by
  let M := buildMaskIn b sup force
  let xs := Uniform2752InteriorBandCore.Exact.trim M.after (blockAtoms b sup force c i)
  let N := M.n * (16 * M.n) ^ (c + i + Uniform2752InteriorBandCore.Exact.forced M)
  let A := 4096 ^ i * Uniform2752InteriorBandCore.fact i
  let D := N * A
  let Q := Uniform2752InteriorBandValue.cdiv (2 ^ 320) (1024 ^ i * Uniform2752InteriorBandCore.fact i)
  let S := (Uniform2752InteriorBandCore.Exact.price coreK M c i
    (Uniform2752InteriorBandCore.Exact.tab
      (Uniform2752InteriorBandCore.Exact.mass (Uniform2752InteriorBandCore.Exact.counts h xs) 15))).2
  change S ≤ Q + 16
  have hn : 0 < M.n :=
    (Short2755.Primary.RootGame.Alias29.Paths.limits (bookOf b)).1
  have dpos : 0 < D := Nat.mul_pos
    (Nat.mul_pos hn (Nat.pow_pos (Nat.mul_pos (by decide) hn)))
    (Nat.mul_pos (Nat.pow_pos (by decide)) (maskFact_pos ⟨i, hi⟩))
  have volume : Uniform2752InteriorBandCore.Exact.weight xs ≤ N * 4 ^ i := by
    exact (Uniform2752InteriorBandCore.Exact.trimWeight M.after _).trans
      (Uniform2752InteriorBandCore.Exact.tokenWeight_le_volume M _ (fun _ => 1) _ c i hf
        (Uniform2752InteriorBandCore.Exact.rankTokens (bookOf b) M rfl))
  have den : (M.n * (16 * M.n) ^ (c + i + Uniform2752InteriorBandCore.Exact.forced M) *
      (2 * coreK.b) ^ i * Uniform2752InteriorBandCore.fact i) = D := by
    change N * 4096 ^ i * Uniform2752InteriorBandCore.fact i = D
    exact Nat.mul_assoc _ _ _
  have pay : D * S ≤ Uniform2752InteriorBandCore.Exact.weight xs * 2 ^ 320 + 16 * D := by
    have p := Uniform2752InteriorBandCore.Exact.priceWeightBound coreK M c i h xs
    rw [den, show M.law = (2 ^ 320 : ℕ) from rfl] at p
    exact p
  apply Nat.le_of_mul_le_mul_left _ dpos
  calc
    D * S ≤ Uniform2752InteriorBandCore.Exact.weight xs * 2 ^ 320 + 16 * D := pay
    _ ≤ (N * 4 ^ i) * 2 ^ 320 + 16 * D :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ volume) _
    _ = N * (4 ^ i * 2 ^ 320) + 16 * D := by rw [Nat.mul_assoc]
    _ ≤ N * (A * Q) + 16 * D :=
      Nat.add_le_add_right (Nat.mul_le_mul_left N (maskRoundingBudget ⟨i, hi⟩)) _
    _ = D * (Q + 16) := by
      rw [Nat.mul_add]
      dsimp only [D]
      ac_rfl

#print axioms canonicalMaskPrice_bound

/-- The original mask-table read inherits the scalar price bound at
every arrival index the core fold can request. -/
theorem canonicalMaskRead_bound (b sup force c h i : ℕ) (hf : force ≤ 4) (hi : i < 5) :
    (((Uniform2752InteriorBandCore.masks coreK (bookProfiles (bookOf b)) (buildMaskIn b sup force)).getD
      []).get c h i).2 ≤
      Uniform2752InteriorBandValue.cdiv (2 ^ 320) (1024 ^ i * Uniform2752InteriorBandCore.fact i) + 16 := by
  rw [buildMaskIn_mask_eq b sup force hf]
  simp only [Option.getD_some, Uniform2752InteriorBandCore.Exact.ideal_get]
  split
  · exact canonicalMaskPrice_bound b sup force c i h hf hi
  · exact Nat.zero_le _

#print axioms canonicalMaskRead_bound

private def maskSumBudget (i : ℕ) : ℕ :=
  Uniform2752InteriorBandValue.cdiv (2 ^ 320) (1024 ^ i * Uniform2752InteriorBandCore.fact i) + 16

theorem buildMaskTabs_read_le (b force day c h i : ℕ) (sites : List ℕ) (hi : i < 5) :
    (((buildMaskTabs b force sites).getD day []).get c h i).2 ≤ maskSumBudget i := by
  unfold buildMaskTabs
  dsimp only
  by_cases forced : force ≠ 0
  · rw [if_pos forced, Uniform2752InteriorBandCore.Exact.getD_map_range]
    by_cases hday : day < 5
    · rw [if_pos hday]
      by_cases same : day = force
      · rw [if_pos same]
        exact canonicalMaskRead_bound b (supportBits sites) force c h i (by omega) hi
      · rw [if_neg same]
        exact Nat.zero_le _
    · rw [if_neg hday]
      exact Nat.zero_le _
  · rw [if_neg forced]
    cases day with
    | zero =>
      rw [List.getD_cons_zero]
      exact canonicalMaskRead_bound b (supportBits sites) 0 c h i (by decide) hi
    | succ j =>
      rw [List.getD_cons_succ, Uniform2752InteriorBandCore.Exact.getD_map_range]
      by_cases hj : j < 4
      · rw [if_pos hj]
        by_cases site : sites.getD j 0 ≠ 0
        · rw [if_pos site]
          exact canonicalMaskRead_bound b (supportBits sites) (j + 1) c h i (by omega) hi
        · rw [if_neg site]
          exact Nat.zero_le _
      · rw [if_neg hj]
        exact Nat.zero_le _

private def forcedRowBudget (m : ℕ) : ℕ :=
  coreK.den * 8192 ^ m * maskSumBudget m

private def plainRowBudget : ℕ → ℕ
  | 0 => coreK.den * maskSumBudget 0
  | i + 1 => 4 * (coreK.den * 8192 ^ (i + 1) / (4096 * (i + 1))) * maskSumBudget i

private def coreRowBudget (m : ℕ) : ℕ := max (forcedRowBudget m) (plainRowBudget m)

theorem coreRowBudget_sum_lt :
    ((List.range 5).map coreRowBudget).sum < 2 ^ coreK.field := by
  decide +kernel

#print axioms buildMaskTabs_read_le
#print axioms coreRowBudget_sum_lt

private theorem sumMap_le_map {α : Type} (xs : List α) (p q : α → ℕ)
    (each : ∀ x ∈ xs, p x ≤ q x) : (xs.map p).sum ≤ (xs.map q).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (each x (List.mem_cons_self ..))
      (ih (fun y hy => each y (List.mem_cons_of_mem _ hy)))

private theorem sumMap_const {α : Type} (xs : List α) (d : ℕ) :
    (xs.map (fun _ => d)).sum = xs.length * d := by
  induction xs with
  | nil => exact (Nat.zero_mul _).symm
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.length_cons, Nat.succ_mul]
    exact Nat.add_comm _ _

private theorem coreWeightRow_le (b force c h m : ℕ) (sites : List ℕ) (hm : m < 5)
    (length : sites.length ≤ 4) (siteCap : ∀ s ∈ sites, s ≤ 262144) :
    let C := buildCoreIn b force 0 0 sites
    ((((Uniform2752InteriorBandCore.weights coreK sites c force).getD m []).map fun w =>
      w.2.2 * ((C.tabs.getD w.1 []).get c h w.2.1).2)).sum ≤ coreRowBudget m := by
  let P := sites.foldl max 0
  have cap : P ≤ coreK.u * 8192 := by
    change sites.foldl max 0 ≤ 262144
    apply List.foldlRecOn
    · exact Nat.zero_le _
    · exact fun a ha s hs => Nat.max_le.mpr ⟨ha, siteCap s hs⟩
  have scale := Uniform2752InteriorBandCore.Exact.scaleOfShape coreK rfl rfl rfl rfl rfl
  let f := fun w : Uniform2752InteriorBandCore.Weight =>
    w.2.2 * (((buildMaskTabs b force sites).getD w.1 []).get c h w.2.1).2
  change (((Uniform2752InteriorBandCore.weights coreK sites c force).getD m []).map f).sum ≤ coreRowBudget m
  rw [Uniform2752InteriorBandCore.Exact.weightRows]
  by_cases hf : force ≠ 0
  · have harrival : m < coreK.arrivals := by
      change m < 14
      omega
    rw [if_pos hf, Uniform2752InteriorBandCore.Exact.getD_map_range, if_pos harrival]
    have weight := Uniform2752InteriorBandCore.Exact.compulsoryPrice_le coreK P c m 8192
      scale harrival cap
    have mask := buildMaskTabs_read_le b force force c h m sites hm
    calc
      _ ≤ forcedRowBudget m := by
        simpa only [Uniform2752InteriorBandCore.Exact.forcedRow, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, Nat.add_zero, f, forcedRowBudget] using Nat.mul_le_mul weight mask
      _ ≤ _ := Nat.le_max_left _ _
  · rw [if_neg hf]
    cases m with
    | zero =>
      rw [List.getD_cons_zero]
      have mask := buildMaskTabs_read_le b force 0 c h 0 sites (by decide)
      calc
        _ ≤ plainRowBudget 0 := by
          simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
            f, plainRowBudget] using Nat.mul_le_mul_left coreK.den mask
        _ ≤ _ := Nat.le_max_right _ _
    | succ i =>
      have harrival : i < coreK.arrivals := by
        change i < 14
        omega
      rw [List.getD_cons_succ, Uniform2752InteriorBandCore.Exact.getD_map_range, if_pos harrival]
      let entries := sites.zipIdx.filter (fun p => c * coreK.u < p.1)
      let bound := coreK.den * 8192 ^ (i + 1) / (4096 * (i + 1))
      let term := fun p : ℕ × ℕ =>
        Uniform2752InteriorBandCore.Exact.extraPrice coreK P c i p.1 *
          (((buildMaskTabs b force sites).getD (p.2 + 1) []).get c h i).2
      change (entries.map term).sum ≤ coreRowBudget (i + 1)
      have count : entries.length ≤ 4 :=
        (List.length_filter_le _ _).trans (by simpa only [List.length_zipIdx] using length)
      have each (p : ℕ × ℕ) (hp : p ∈ entries) : term p ≤ bound * maskSumBudget i := by
        have site := siteCap p.1 (List.fst_mem_of_mem_zipIdx (List.mem_filter.mp hp).1)
        have weight : Uniform2752InteriorBandCore.Exact.extraPrice coreK P c i p.1 ≤ bound := by
          apply (Nat.le_div_iff_mul_le (by omega : 0 < 4096 * (i + 1))).mpr
          exact Uniform2752InteriorBandCore.Exact.extraPrice_mul_le coreK P c i p.1 8192
            scale harrival cap site
        exact Nat.mul_le_mul weight (buildMaskTabs_read_le b force (p.2 + 1) c h i sites (by omega))
      calc
        (entries.map term).sum ≤ (entries.map (fun _ => bound * maskSumBudget i)).sum :=
          sumMap_le_map entries _ _ each
        _ = entries.length * (bound * maskSumBudget i) := sumMap_const _ _
        _ ≤ 4 * (bound * maskSumBudget i) := Nat.mul_le_mul_right _ count
        _ = plainRowBudget (i + 1) := (Nat.mul_assoc _ _ _).symm
        _ ≤ _ := Nat.le_max_right _ _

/-- Every checked cell fits when the four installed site prices satisfy
the explicit cap. -/
theorem buildCoreIn_cell_lt (b force hi lo c h : ℕ) (sites : List ℕ)
    (length : sites.length ≤ 4) (siteCap : ∀ s ∈ sites, s ≤ 262144) :
    (Uniform2752InteriorBandCore.Exact.checkedCell coreK (buildCoreIn b force hi lo sites) c h).2.2 <
      2 ^ coreK.field := by
  let C := buildCoreIn b force hi lo sites
  let active := Uniform2752InteriorBandCore.Exact.activeCount coreK C
  let ws := Uniform2752InteriorBandCore.weights coreK sites c force
  let f := if force ≠ 0 then 1 else 0
  let term := fun m =>
    if h ≤ m + c + f ∧ m + c + f ≤ h + hi then
      ((((ws.take active).getD m []).map fun w =>
        w.2.2 * ((C.tabs.getD w.1 []).get c h w.2.1).2)).sum
    else 0
  have eq : (Uniform2752InteriorBandCore.Exact.checkedCell coreK C c h).2.2 =
      ((List.range active).map term).sum :=
    Uniform2752InteriorBandCore.Exact.cell_packingSum coreK C (ws.take active) c h
  have cutoff : active = 5 ∨ active = 1 := by
    change (if sites.any (· ≠ 0) then 5 else 1) = 5 ∨ (if sites.any (· ≠ 0) then 5 else 1) = 1
    split <;> simp
  have each (m : ℕ) (hm : m ∈ List.range active) : term m ≤ coreRowBudget m := by
    have hm' := List.mem_range.mp hm
    have h5 : m < 5 := by rcases cutoff with h | h <;> omega
    have read : (ws.take active).getD m [] = ws.getD m [] := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hm']
    unfold term
    split
    · rw [read]
      exact coreWeightRow_le b force c h m sites h5 length siteCap
    · exact Nat.zero_le _
  rw [eq]
  refine (sumMap_le_map (List.range active) term coreRowBudget each).trans_lt ?_
  rcases cutoff with h | h
  · simpa only [h] using coreRowBudget_sum_lt
  · rw [h]
    decide +kernel

/-- The core output is present under the explicit site cap. It is the
same list of rows emitted by the original guarded fold. -/
theorem buildCoreIn_exists (b force hi lo : ℕ) (sites : List ℕ)
    (length : sites.length ≤ 4) (siteCap : ∀ s ∈ sites, s ≤ 262144) :
    ∃ rows, Uniform2752InteriorBandCore.core coreK (buildCoreIn b force hi lo sites) = some rows := by
  refine ⟨_, (Uniform2752InteriorBandCore.Exact.coreSuccess coreK _ _).mpr ⟨?_, rfl⟩⟩
  intro c _ h _
  exact buildCoreIn_cell_lt b force hi lo c h sites length siteCap

#print axioms buildCoreIn_cell_lt
#print axioms buildCoreIn_exists

/-- All entries of the installed rate object fit the explicit site cap. -/
def ArrivalSitesCap (R : Uniform2752InteriorBandRates.Rates) : Prop :=
  ∀ row ∈ R.arrivals, ∀ site ∈ row, site ≤ 262144

/-- The check looks only at the arrival values read by the canonical core. -/
def checkArrivalSites (R : Uniform2752InteriorBandRates.Rates) : Bool :=
  R.arrivals.all fun row => row.all fun site => decide (site ≤ 262144)

theorem checkArrivalSites_sound (R : Uniform2752InteriorBandRates.Rates)
    (h : checkArrivalSites R = true) : ArrivalSitesCap R := by
  intro row hrow site hsite
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h row hrow) site hsite)

private theorem blockSites_length (R : Uniform2752InteriorBandRates.Rates) (b f : ℕ) :
    (blockSites R b f).length = 4 := by simp [blockSites]

theorem blockSites_le_of_arrivals (R : Uniform2752InteriorBandRates.Rates) (b f : ℕ)
    (cap : ArrivalSitesCap R) : ∀ site ∈ blockSites R b f, site ≤ 262144 := by
  intro site hs
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
  let rows := R.arrivals[f / 2]?
  change ((R.arrivals.getD (f / 2) []).getD (4 * b + j) 0) ≤ 262144
  simp only [List.getD_eq_getElem?_getD]
  change ((rows.getD [])[4 * b + j]?).getD 0 ≤ 262144
  cases hr : rows with
  | none => simp
  | some row =>
    have hrow : row ∈ R.arrivals := List.mem_of_getElem? hr
    change (row[4 * b + j]?).getD 0 ≤ 262144
    cases hv : row[4 * b + j]? with
    | none => simp
    | some value => exact cap row hrow value (List.mem_of_getElem? hv)

/-- A checked rate object gives a successful core computation in the
canonical matrix. -/
theorem buildMatIn_core_present (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) (b f force free : ℕ) (cap : ArrivalSitesCap R) :
    ∃ rows,
      Uniform2752InteriorBandCore.core coreK
        (buildCoreIn b force (exitCap k c b)
          (if prev = 0 then 0 else exitCap k (c.1, prev, c.2.2) b) (blockSites R b f)) = some rows ∧
      (buildMatIn k c prev R b f force free).core = rows := by
  obtain ⟨rows, ok⟩ := buildCoreIn_exists b force (exitCap k c b)
    (if prev = 0 then 0 else exitCap k (c.1, prev, c.2.2) b) (blockSites R b f)
    (blockSites_length R b f).le (blockSites_le_of_arrivals R b f cap)
  refine ⟨rows, ok, ?_⟩
  unfold buildMatIn
  dsimp only
  simp only [ok, Option.getD_some]

/-- Finite check of the rate cap across precisely the selected cases of
one width and load pair. -/
def checkSitesPair (k : Fin 3) (q : ℕ) : Bool :=
  [false, true].all fun t =>
    (List.range 28).all fun j =>
      if j ∈ dates k t then
        (caps q (selected k q t j)).all fun e => checkArrivalSites (bandRates k q (t,e,j))
      else true

theorem checkSitesPair_sound (k : Fin 3) (q : ℕ) (ok : checkSitesPair k q = true) :
    ∀ c ∈ cases selected k q, ArrivalSitesCap (bandRates k q c) := by
  rintro ⟨t, e, j⟩ hc
  obtain ⟨date, cap⟩ := mem_cases.mp hc
  have jlt : j < 28 := (Finset.mem_Ico.mp (by simpa only [dates] using date)).2
  have ht : t ∈ [false, true] := by cases t <;> simp
  have atClass := List.all_eq_true.mp ok t ht
  have atDate := List.all_eq_true.mp atClass j (List.mem_range.mpr jlt)
  rw [if_pos date] at atDate
  exact checkArrivalSites_sound _ (List.all_eq_true.mp atDate e cap)

#print axioms buildMatIn_core_present
#print axioms checkSitesPair_sound

/-- Exact `(quietCount, loudCount)` partition of the 16-mask survivor table at `c_out`;
    by `Exact.conserve`, `qCount + lCount ≤ n^(1 + c_in + m_arr + forced) * v_poly[c_out]`. -/
def tailMaskCounts (M : Uniform2752InteriorBandMatrix.MatIn)
    (b sup force c_in m_arr c_out : ℕ) : ℕ × ℕ :=
  let fs := Uniform2752InteriorBandCore.Exact.tab
    (Uniform2752InteriorBandCore.Exact.mass
      (Uniform2752InteriorBandCore.Exact.counts c_out
        (blockAtoms b sup force c_in m_arr)) 15)
  let req := Uniform2752InteriorBandMatrix.required M
  let fsAllowed := if req = 0 then fs
    else fs.zipIdx.map fun p => if p.2 &&& req = 0 then 0 else p.1
  let tot := fsAllowed.sum
  if M.last then (tot, 0)
  else
    let q := fsAllowed.getD req 0
    (q, tot - q)

private theorem getD_zero_le_sum (xs : List ℕ) (i : ℕ) : xs.getD i 0 ≤ xs.sum := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getD_cons_succ, List.sum_cons]
      exact (ih i).trans (Nat.le_add_left _ _)

private theorem keepMasks_sum_le (req base : ℕ) (xs : List ℕ) :
    ((xs.zipIdx base).map (fun p => if p.2 &&& req = 0 then 0 else p.1)).sum ≤ xs.sum := by
  induction xs generalizing base with
  | nil => simp
  | cons x xs ih =>
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons]
    have tail := ih (base + 1)
    split <;> omega

private theorem maskPartition_total (last : Bool) (req : ℕ) (xs : List ℕ) :
    let pair := if last then (xs.sum, 0) else (xs.getD req 0, xs.sum - xs.getD req 0)
    pair.1 + pair.2 = xs.sum := by
  cases last
  · exact Nat.add_sub_of_le (getD_zero_le_sum xs req)
  · exact Nat.add_zero _

/-- The quiet and loud tail counts together are bounded by the exact
unfiltered coefficient for the physical block and exit count. -/
theorem tailMaskCounts_sum_le (M : Uniform2752InteriorBandMatrix.MatIn)
    (b sup force c_in m_arr c_out : ℕ) (hf : force ≤ 4) :
    let ql := tailMaskCounts M b sup force c_in m_arr c_out
    let inp := buildMaskIn b sup force
    ql.1 + ql.2 ≤
      Short2755.Primary.RootGame.Alias29.Paths.radix b ^
        (c_in + m_arr + Uniform2752InteriorBandCore.Exact.forced inp + 1) *
        (Uniform2752InteriorBandCore.Exact.tailPoly inp c_in m_arr).getD c_out 0 := by
  let ys := Uniform2752InteriorBandCore.Exact.counts c_out (blockAtoms b sup force c_in m_arr)
  let xs := Uniform2752InteriorBandCore.Exact.tab (Uniform2752InteriorBandCore.Exact.mass ys 15)
  let req := Uniform2752InteriorBandMatrix.required M
  let kept := if req = 0 then xs else xs.zipIdx.map fun p => if p.2 &&& req = 0 then 0 else p.1
  have retained : kept.sum ≤ xs.sum := by
    dsimp only [kept]
    split
    · exact Nat.le_refl _
    · exact keepMasks_sum_le req 0 xs
  have total : xs.sum = _ := Uniform2752InteriorBandCore.Exact.conserve ys
  rw [total] at retained
  let inp := buildMaskIn b sup force
  let bound := Short2755.Primary.RootGame.Alias29.Paths.radix b ^
      (c_in + m_arr + Uniform2752InteriorBandCore.Exact.forced inp + 1) *
      (Uniform2752InteriorBandCore.Exact.tailPoly inp c_in m_arr).getD c_out 0
  have physical : Uniform2752InteriorBandCore.Exact.mass ys 0 0 = bound := by
    dsimp only [ys]
    rw [blockAtoms_at_block]
    exact Uniform2752InteriorBandCore.Exact.tailLaw (buildMaskIn b sup force) b c_in m_arr c_out hf
  rw [physical] at retained
  exact (maskPartition_total M.last req kept).le.trans retained

#print axioms tailMaskCounts_sum_le

/-- Unscaled core step weight at `(c_in, c_out, m_adm, t_side)` (zero for `c_in ≥ M.k`). -/
def rawCoreStep (M : Uniform2752InteriorBandMatrix.MatIn)
    (c_in c_out : ℕ) (m_adm t_side : Bool) : ℚ :=
  let matching := M.core.filter fun r =>
    (r.1 == c_in) && (r.2.1 == c_out) && (r.2.2.1 == m_adm.toNat)
  let num := (matching.map fun r =>
    let ab := Uniform2752InteriorBandMatrix.split Dated.mk M r.1 r.2.1 r.2.2.2
    (if t_side then ab.2 else ab.1) * Dated.mk.scale).sum
  (num : ℚ) / (foldDen : ℚ)

private def tailStepDen (b : ℕ) (T : Uniform2752InteriorBandCore.TailIn)
    (c_in m_arr : ℕ) : ℕ :=
  let n := Short2755.Primary.RootGame.Alias29.Paths.radix (bookOf b)
  let f := if T.force ≠ 0 then 1 else 0
  n * (16 * n) ^ (c_in + m_arr + f) * (2 * coreK.b * coreK.u) ^ m_arr *
    Uniform2752InteriorBandCore.fact m_arr * (2 ^ 88) ^ 4

/-- The raw tail denominator times the entering scale is the rank count
times the exact integer divisor and the four slot scales. -/
theorem tailStepDen_scaled (b : ℕ) (T : Uniform2752InteriorBandCore.TailIn)
    (c_in m_arr : ℕ) :
    let n := Short2755.Primary.RootGame.Alias29.Paths.radix (bookOf b)
    let f := if T.force ≠ 0 then 1 else 0
    tailStepDen b T c_in m_arr * 16 ^ (c_in - T.k) =
      n ^ (c_in + m_arr + f + 1) *
        Uniform2752InteriorBandCore.Exact.tailDiv coreK T c_in m_arr f * (2 ^ 88) ^ 4 := by
  intro n f
  rw [Uniform2752InteriorBandCore.Exact.tailDiv, show coreK.ratio = 16 from rfl]
  change n * (16 * n) ^ (c_in + m_arr + f) * (2 * coreK.b * coreK.u) ^ m_arr *
      Uniform2752InteriorBandCore.fact m_arr * (2 ^ 88) ^ 4 * 16 ^ (c_in - T.k) =
    n ^ (c_in + m_arr + f + 1) *
      (16 ^ (c_in + m_arr + f) * 16 ^ (c_in - T.k) * (2 * coreK.b * coreK.u) ^ m_arr *
        Uniform2752InteriorBandCore.fact m_arr) * (2 ^ 88) ^ 4
  rw [Nat.mul_pow 16 n, Nat.pow_succ n (c_in + m_arr + f)]
  ac_rfl

/-- Every occurrence in the canonical tail loops has an exact integer
scale in the installed mass. -/
theorem buildTailIn_tailDiv_dvd (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) (b flag force c_in m_arr : ℕ)
    (hc : c_in < min ((buildTailIn k c prev R b flag force).before + 1) 29)
    (hm : m_arr < if (buildTailIn k c prev R b flag force).support ≠ 0
      then 15 - (if force ≠ 0 then 1 else 0) else 1) :
    Uniform2752InteriorBandCore.Exact.tailDiv coreK (buildTailIn k c prev R b flag force)
      c_in m_arr (if force ≠ 0 then 1 else 0) ∣ coreK.mass := by
  let T := buildTailIn k c prev R b flag force
  have shape : 28 ≤ T.k ∨
      (T.before ≤ 18 ∧ 7 ≤ T.k) ∨ (T.before ≤ 12 ∧ 4 ≤ T.k) := by
    change 28 ≤ bookK b ∨ (bookBefore b ≤ 18 ∧ 7 ≤ bookK b) ∨
      (bookBefore b ≤ 12 ∧ 4 ≤ bookK b)
    unfold bookBefore bookK Boundary.centers
    split_ifs <;> omega
  change c_in < min (T.before + 1) 29 at hc
  have ranges := Nat.lt_min.mp hc
  have hc' : c_in ≤ 28 := by omega
  have ht : c_in ≤ T.before := by omega
  have hm' : m_arr + (if force ≠ 0 then 1 else 0) ≤ 14 := by
    change m_arr < if T.support ≠ 0 then 15 - (if force ≠ 0 then 1 else 0) else 1 at hm
    by_cases support : T.support ≠ 0 <;> by_cases forced : force ≠ 0 <;>
      simp only [support, forced, if_true, if_false] at hm ⊢ <;> omega
  exact Uniform2752InteriorBandCore.Exact.tailDivides coreK T (by decide) rfl rfl rfl
    shape c_in m_arr (if force ≠ 0 then 1 else 0) hc' ht hm'

#print axioms tailStepDen_scaled
#print axioms buildTailIn_tailDiv_dvd

/-- Unscaled tail step weight at `(b, M, T, c_in, c_out, m_adm, t_side)`. -/
def rawTailStep (b : ℕ) (M : Uniform2752InteriorBandMatrix.MatIn)
    (T : Uniform2752InteriorBandCore.TailIn)
    (c_in c_out : ℕ) (m_adm t_side : Bool) : ℚ :=
  if min (T.before + 1) 29 ≤ c_in ∨ T.after < c_out then 0
  else
    let forced := if T.force ≠ 0 then 1 else 0
    let ms := if T.support ≠ 0 then 15 - forced else 1
    let cap := M.slots.foldl (fun p s => p * max Dated.mk.cost s.fee) 1
    let p_rem := M.sites.foldl max 0 - Dated.mk.u * min c_in T.k
    ((List.range ms).map fun m_arr =>
      if (T.k ≤ c_in ∨ coreK.small ≤ m_arr) ∧ c_out ≤ c_in + m_arr + forced then
        let d_exit := c_in + m_arr + forced - c_out
        if d_exit ≤ T.hi ∧ decide (T.lo = 0 ∨ T.lo < d_exit) = m_adm then
          let ql := tailMaskCounts M b T.support T.force c_in m_arr c_out
          let cnt := if t_side then ql.2 else ql.1
          ((cnt * p_rem ^ m_arr * cap : ℕ) : ℚ) / (tailStepDen b T c_in m_arr : ℚ)
        else 0
      else 0).sum

/-- Single-mode unscaled physical transition upper weight `rawStep` at `(b, d, s, x)`.
    The guard uniquely pins all four components of `x : State` for fixed `(c_out, m_adm, t_side)`,
    making `x ↦ x.2.2.1.val` injective on the support of `rawStep ... b d s`. -/
def rawStep (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) (b d : ℕ) (s x : State) : ℚ :=
  let f := (addr b s).flag
  let mode := opMode c.2.2 b d
  let c_in := s.2.2.1.val
  let c_out := x.2.2.1.val
  let m_adm := decide (mark b s x)
  let t_side := rightBit x
  if b < 11 ∧
      x.1.val = nextCode c.2.2 b d ∧
      x.2.1.val = (2 * f + t_side.toNat) % 8 ∧
      (9 ≤ b → t_side = false) ∧
      (b = 10 → goodEnd x) then
    let M := opMatIn k c prev R b f mode
    let T := opTailIn k c prev R b f mode
    rawCoreStep M c_in c_out m_adm t_side + rawTailStep b M T c_in c_out m_adm t_side
  else 0

/-- Scaled quiet (`t_side = false`) tail allowance at uncompressed `c_in` and compressed exit `j`. -/
def tailQuiet (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) (b f mode c_in j : ℕ) (m_adm : Bool) : ℚ :=
  let M := opMatIn k c prev R b f mode
  let T := opTailIn k c prev R b f mode
  if Boundary.index b c_in < Gather.size M ∧ j ≤ M.l then
    ∑ c_out ∈ (Finset.range (T.after + 1)).filter (fun h => Boundary.index (b + 1) h = j),
      rawTailStep b M T c_in c_out m_adm false *
        (Boundary.scale (b + 1) c_out / Boundary.scale b c_in)
  else 0

/-- Scaled loud (`t_side = true`) tail allowance at uncompressed `c_in` and compressed exit `j`. -/
def tailLoud (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) (b f mode c_in j : ℕ) (m_adm : Bool) : ℚ :=
  let M := opMatIn k c prev R b f mode
  let T := opTailIn k c prev R b f mode
  if Boundary.index b c_in < Gather.size M ∧ j ≤ M.l then
    ∑ c_out ∈ (Finset.range (T.after + 1)).filter (fun h => Boundary.index (b + 1) h = j),
      rawTailStep b M T c_in c_out m_adm true *
        (Boundary.scale (b + 1) c_out / Boundary.scale b c_in)
  else 0

/-- Deterministic singleton envelope pair at `(b, f, mode, n, j, m_adm)`. -/
def upperPair (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) (b f mode n j : ℕ) (m_adm : Bool) : Pair :=
  let M := opMatIn k c prev R b f mode
  let ac := aCore M n j m_adm
  let cs := (Finset.range (Dated.before b + 1)).filter (fun c_in => Boundary.index b c_in = n)
  ⟨ac.left  + ∑ c_in ∈ cs, tailQuiet k c prev R b f mode c_in j m_adm,
   ac.right + ∑ c_in ∈ cs, tailLoud  k c prev R b f mode c_in j m_adm⟩

/-- Singleton `Dated.Needs` eliminating state-pair `Cross` casework via `Dated.common_iff`. -/
def canonicalNeeds (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) : Dated.Needs :=
  fun b f mode n j m_adm => { upperPair k c prev R b f mode n j m_adm }

theorem canonicalNeeds_populated (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) :
    Dated.Populated (canonicalNeeds k c prev R) :=
  fun _ _ _ _ _ _ => Finset.singleton_nonempty _

theorem canonicalNeeds_envelope (k : Fin 3) (c : Case) (prev : ℕ)
    (R : Uniform2752InteriorBandRates.Rates) (b f mode n j : ℕ) (m_adm : Bool) :
    Dated.envelope (canonicalNeeds k c prev R) (canonicalNeeds_populated k c prev R)
      b f mode n j m_adm =
    upperPair k c prev R b f mode n j m_adm := by
  simp [Dated.envelope, Dated.peak, canonicalNeeds]

/-- First-block sieve row `[v0] ++ xs` at `(q, menu, c_in)`. -/
def firstSieveRow (q : ℕ) (menu : Dated.Menu) (c_in : ℕ) : List ℕ :=
  upperRef q (menu.front.rate c_in menu.cap) menu.first menu.triple menu.K

def firstH0 (q : ℕ) (menu : Dated.Menu) (c_in : ℕ) : ℚ :=
  ((firstSieveRow q menu c_in).headD 0 : ℚ)

def firstXs (q : ℕ) (menu : Dated.Menu) (c_in : ℕ) : List ℕ :=
  (firstSieveRow q menu c_in).tail

def firstH (q : ℕ) (c : Case) (l : Ledger) (menu : Dated.Menu) (c_in i : ℕ) : ℚ :=
  if i + 1 ≤ (if c.1 then 2 else 6) ∧ c.2.2 + i + 1 < 44 ∧
      (∀ x ∈ (l.data q c).flags ((c.2.2 + i + 1) / 4), x.forced ((c.2.2 + i + 1) % 4) ≠ none) then
    (((firstXs q menu c_in).getD i 0 : ℕ) : ℚ)
  else 0

/-- Un-gated `Weight` combining ordinary steps (`b ≠ c.2.2 / 4`) and the `handoff`-scaled
    first-block age mixture (`b = c.2.2 / 4`). -/
def rawJointWeight (k : Fin 3) (q : ℕ) (c : Case) (prev : ℕ) : Weight :=
  let R := bandRates k q c
  let l := jointLedgers k q c prev
  fun b s x =>
    if b = c.2.2 / 4 then
      let menu := l.menu (addr b s).flag
      let c_in := s.2.2.1.val
      let xs := firstXs q menu c_in
      let H0 := firstH0 q menu c_in
      let H := firstH q c l menu c_in
      handoff * ∑ d ∈ Finset.range 13,
        rawStep k c prev R b d s x * (Dated.ageNum xs H0 H d / 2 ^ 231)
    else
      rawStep k c prev R b (addr b s).change s x

/-- Canonical `Weight` for `LedgerProof.w`, restricted to `EdgeLive` edges of `S` via `edgeRows`. -/
def jointWeight {k : Fin 3} {q : ℕ} (S : Source k q) (c : Case) (prev : ℕ) : Weight :=
  edgeRows (supported S.family c) (rawJointWeight k q c prev)

end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
