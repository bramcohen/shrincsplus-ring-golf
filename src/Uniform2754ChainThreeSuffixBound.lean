import Uniform2754ChainThreeReturnCharge
import Uniform2754ChainRepairPhysicalSupply
import Uniform2754HighLoadCarrierAccept

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Three-grid brief **SuffixBound**
(`docs/reduction/ThreeGridLeanPlan.md`, "Suffix and numerical proofs"). This is the rational
operator `reference` of `docs/reduction/scripts/Uniform2754WorkerThreeUnitReturn.py` (the
unoptimized form of `roll` and `suffix`). It is the old rolling step with the UnitReturn §3
factor `returnFactor t fresh r v` (`t = h − r`, `v` the D choices), applied per index before
the C and D columns are merged (`docs/reduction/Uniform2754WorkerThreeUnitReturn.md` §3).

* `rgain e w j r s`: `1` on the last word (`e`, date 32, where the script uses the original
  `exact.roll`), otherwise `returnFactor (j+r+s−w.returns) w.fresh w.returns s`. It lies in
  `[0,1]`.
* `rlane`, `rentry`, `rroll`: `Rolling.lane`/`entry`/`roll` with the factor inside the
  `(j,r,s)` sum (`Rolling.expand`). `rlaneLe`/`rrollLe` compare with the old operator, and
  `rlaneLast`/`rrollLast` show it is the old operator at the last word. `rrollMono` is the analogue
  of `Rolling.rollMono`. `rlaneScale` shows that `rlane` reads a block through its shape and is
  linear in its mass.
* The physical interface. `rcost s y = y.cost s * rgain …` on an anonymous strip.
  `gainEq` identifies the bin gain of `ReturnCharge.binCharge` with `rgain` of the bin's strip.
  `rlaneSum`, `rcombined` and `racceptsOf` are the analogues of `Colors.laneSum`,
  `Colors.combined` and `CarrierAccept.acceptsOf` (supply + cover ⇒ accept).
* Suffix tables. `rrolled L d` is `endTable` at `d ≥ 36` and `rroll (L d) (rrolled L (d+4))`
  below. `rrolledGood`, `rrolledSteps` (equality on every block date) and `endSupport` (the table
  at 36 is supported on terminal censuses `⟨k,0,h,0,0⟩`). `rrolledLast`: when the step at 32 has
  its `last` flag, that step is the original. `rrolledLe`: the new tables never exceed `rolled`.
* Cut tables. `Step.named ℓ` keeps the menu blocks with `ℓ ≤ marks − early`
  (`m − e ≥ ℓ`, NamedLink's admission on the first aligned transition with `ℓ` named B labels).
  `cutTable L ℓ c` rolls the named step at `c` against `rrolled L (c+4)`. `cutZero`:
  `ℓ = 0` is `rrolled L c`, the table fed to the preceding step. `cutAnti`: larger `ℓ` gives a
  smaller table. `Supply.named` and `namedCovers` give the per-entry check for the canonical step
  with only the rows the admission keeps.

No hypotheses beyond the per-theorem ones. Every statement holds for every step family `L`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
set_option Elab.async false

namespace Coins.Account.SuffixBound
open Rolling

/-! ### The operator -/

/-- The UnitReturn factor on one index `(j,r,s)`: `1` on the last word. -/
def rgain (e : Bool) (w : Rolling.Block) (j r s : ℕ) : ℚ :=
  if e then 1 else returnFactor (j+(r+s)-w.returns) w.fresh w.returns s

theorem rgainNN (e : Bool) (w : Rolling.Block) (j r s : ℕ) : 0 ≤ rgain e w j r s := by
  unfold rgain
  split
  · exact zero_le_one
  · exact returnFactorNonneg ..

theorem rgainLe (e : Bool) (w : Rolling.Block) (j r s : ℕ) : rgain e w j r s ≤ 1 := by
  unfold rgain
  split
  · exact le_rfl
  · exact returnFactorLeOne ..

theorem weightNN (b c d j r s : ℕ) : 0 ≤ Rolling.weight b c d j r s := by
  unfold Rolling.weight
  positivity

/-- The revised Rolling.lane: the factor sits inside the `(j,r,s)` sum, before C and D merge. -/
def rlane (e : Bool) (w : Rolling.Block) (p z : Census) : ℚ :=
  ∑ j ∈ range (p.b+1), ∑ r ∈ range (p.c+1), ∑ s ∈ range (p.d+1),
    Rolling.weight p.b p.c p.d j r s * Rolling.advance e w p z j (r+s) * rgain e w j r s

theorem rlaneNN (e : Bool) {w : Rolling.Block} (v : w.valid) (p z : Census) : 0 ≤ rlane e w p z :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (mul_nonneg (weightNN ..) (Rolling.advanceNN e v ..)) (rgainNN ..)

theorem rlaneLe (e : Bool) {w : Rolling.Block} (v : w.valid) (p z : Census) :
    rlane e w p z ≤ Rolling.lane e w p z := by
  rw [Rolling.expand]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ =>
    mul_le_of_le_one_right (mul_nonneg (weightNN ..) (Rolling.advanceNN e v ..)) (rgainLe ..)

theorem rlaneLast (w : Rolling.Block) (p z : Census) : rlane true w p z = Rolling.lane true w p z := by
  rw [Rolling.expand]
  simp only [rlane,rgain,if_true,mul_one]

theorem rlaneZero (e : Bool) {w : Rolling.Block} (v : w.valid) {p z : Census} (lt : z.load < p.load) :
    rlane e w p z = 0 := by
  have old : Rolling.lane e w p z = 0 := by
    by_contra h
    exact (not_le.mpr lt) (Rolling.active e v h)
  exact le_antisymm ((rlaneLe e v p z).trans old.le) (rlaneNN e v p z)

open CarrierAccept in
/-- `rlane` is the mass times the revised Rolling.lane of the unit block of the same shape. -/
theorem rlaneScale (e : Bool) (w : Rolling.Block) (p z : Census) :
    rlane e w p z = massOf w * rlane e (unitOf (shapeOf w)) p z := by
  unfold rlane
  simp only [mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  have g : rgain e w j r s = rgain e (unitOf (shapeOf w)) j r s := rfl
  have h : Rolling.advance e w p z j (r+s) = massOf w * Rolling.advance e (unitOf (shapeOf w)) p z j (r+s) := by
    by_cases c : Rolling.admissible w p j (r+s) ∧ Rolling.changed e w p j (r+s) = z
    · have c' : Rolling.admissible (unitOf (shapeOf w)) p j (r+s) ∧
          Rolling.changed e (unitOf (shapeOf w)) p j (r+s) = z := c
      rw [Rolling.advance,if_pos c,Rolling.advance,if_pos c']
      show w.rank*w.marker*Rolling.release e w (j+(r+s)-w.returns) =
        w.rank*w.marker*(1*1*Rolling.release e w (j+(r+s)-w.returns))
      ring
    · have c' : ¬(Rolling.admissible (unitOf (shapeOf w)) p j (r+s) ∧
          Rolling.changed e (unitOf (shapeOf w)) p j (r+s) = z) := c
      rw [Rolling.advance,if_neg c,Rolling.advance,if_neg c',mul_zero]
  rw [h,g]
  ring

def rentry (S : Rolling.Step) (p z : Census) := ((S.menu p).map fun w => rlane S.last w p z).sum

def rroll (S : Rolling.Step) (T : Table) : Table := fun z => ∑ p ∈ S.source, T p * rentry S p z

theorem mapSumLe {l : List Rolling.Block} {f g : Rolling.Block → ℚ} (h : ∀ w ∈ l, f w ≤ g w) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih fun w m => h w (List.mem_cons_of_mem _ m))

theorem rentryNN (S : Rolling.Step) {p : Census} (h : p ∈ S.source) (z : Census) : 0 ≤ rentry S p z := by
  apply List.sum_nonneg
  intro x m
  obtain ⟨w,l,rfl⟩ := List.mem_map.mp m
  exact rlaneNN _ (S.valid p h w l) p z

theorem rentryLe (S : Rolling.Step) {p : Census} (h : p ∈ S.source) (z : Census) :
    rentry S p z ≤ Rolling.entry S p z :=
  mapSumLe fun w m => rlaneLe _ (S.valid p h w m) p z

theorem rentryZero (S : Rolling.Step) {p : Census} (h : p ∈ S.source) (z : Census) (lt : z.load < p.load) :
    rentry S p z = 0 :=
  le_antisymm ((rentryLe S h z).trans (Rolling.entryZero S h z lt).le) (rentryNN S h z)

theorem rrollGood (S : Rolling.Step) {T : Table} (g : good T) : good (rroll S T) := fun z =>
  sum_nonneg fun p m => mul_nonneg (g p) (rentryNN S m z)

theorem rrollLe (S : Rolling.Step) {T : Table} (g : good T) (z : Census) : rroll S T z ≤ Rolling.roll S T z :=
  sum_le_sum fun p m => mul_le_mul_of_nonneg_left (rentryLe S m z) (g p)

theorem rrollLast (S : Rolling.Step) (h : S.last = true) (T : Table) : rroll S T = Rolling.roll S T := by
  funext z
  unfold rroll Rolling.roll rentry Rolling.entry
  simp only [h,rlaneLast]

theorem rrollMono (S : Rolling.Step) {T U : Table} (z : Census)
    (le : ∀ p ∈ S.source, p.load ≤ z.load → T p ≤ U p) :
    rroll S T z ≤ rroll S U z := by
  apply sum_le_sum
  intro p m
  by_cases a : p.load ≤ z.load
  · exact mul_le_mul_of_nonneg_right (le p m a) (rentryNN S m z)
  simp only [rentryZero S m z (by omega),mul_zero,le_refl]

/-! ### The physical interface -/

open Colors Wide.Repair.Hybrid
variable {n s g q f : ℕ} {M : Policies} {z : Lanes n}

/-- The factor of an anonymous strip, read from its block and its index `(j,r,k)`. -/
def yGain (s : ℕ) (y : Anonymous) : ℚ := rgain (decide (s=32)) y.strip.block y.j y.r y.k

def rcost (s : ℕ) (y : Anonymous) : ℚ := y.cost s * yGain s y

/-- The gain of `ReturnCharge.binCharge` is the factor of the bin's anonymous strip. -/
theorem gainEq (g s : ℕ) (b : Bin n) (z : Lanes n) :
    ReturnCharge.gain g s b = yGain s (anon z (chart g s b)) := by
  unfold ReturnCharge.gain yGain rgain
  by_cases h : s = 32
  · simp only [h,if_true,decide_true]
  · simp only [h,if_false,decide_false,Bool.false_eq_true]
    rfl

def rpart (s : ℕ) (t : Colors.Strip) (p a : Census) (i : Slots) :=
  Colors.part s t p a i * rgain (decide (s=32)) t.block i.1 i.2.1 i.2.2

theorem rpart_nn {t : Colors.Strip} (v : t.w.valid) (s : ℕ) (p a : Census) (i : Slots) :
    0 ≤ rpart s t p a i := mul_nonneg (part_nn v s p a i) (rgainNN ..)

theorem rpart_eq {y : Anonymous} (h : y.live g q f s M z) :
    rcost s y = rpart s y.strip y.P (census z) (Colors.index y) := by
  unfold rcost rpart yGain
  rw [(part_eq h).2.2]
  rfl

theorem rlaneSum {V : Finset Anonymous} {t : Colors.Strip} {p : Census}
    (live : ∀ y∈V, y.live g q f s M z)
    (same : ∀ y∈V, y.strip=t ∧ y.P=p)
    (nonempty : V.Nonempty) :
    (∑ y∈V, rcost s y) ≤ rlane (decide (s=32)) t.block p (census z) := by
  have valid : t.w.valid := by
    obtain ⟨y,hy⟩ := nonempty
    rw [←(same y hy).1]
    exact (part_eq (live y hy)).1
  have inj : Set.InjOn Colors.index V := by
    intro a ha b hb e
    have t1 := (same a ha).1.trans (same b hb).1.symm
    have t2 := (same a ha).2.trans (same b hb).2.symm
    cases a
    cases b
    simp only [Colors.index,Prod.mk.injEq] at e
    rw [Anonymous.mk.injEq]
    exact ⟨t1,t2,e⟩
  have sub : V.image Colors.index ⊆ ranges p := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    rw [←(same y hy).2]
    exact (part_eq (live y hy)).2.1
  calc
    _ = ∑ i∈V.image Colors.index, rpart s t p (census z) i := by
      rw [sum_image inj]
      exact sum_congr rfl fun y hy => by
        rw [←(same y hy).1,←(same y hy).2]; exact rpart_eq (live y hy)
    _ ≤ ∑ i∈ranges p, rpart s t p (census z) i :=
      sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => rpart_nn valid _ _ _ i)
    _ = _ := by simp only [rlane,ranges,sum_product,rpart,Colors.part]

/-- The revised `Colors.accepts`. -/
def raccepts {n : ℕ} (g q f s : ℕ) (M : Policies) (S : Rolling.Step) :=
  ∀ z : Lanes n, ∀ p : Census, ∀ U : Finset Colors.Strip,
    (∀ t∈U, ∃ y : Anonymous, y.live g q f s M z ∧ y.P=p ∧ y.strip=t) →
    U.Nonempty → p ∈ S.source ∧
      (∑ t∈U, rlane (decide (s=32)) t.block p (census z)) ≤ rentry S p (census z)

theorem rcoverLanes {V : Finset Anonymous} {p : Census} {S : Rolling.Step}
    (live : ∀ y∈V, y.live g q f s M z) (same : ∀ y∈V, y.P=p)
    (nonempty : V.Nonempty) (h : raccepts (n:=n) g q f s M S) :
    p ∈ S.source ∧ (∑ y∈V, rcost s y) ≤ rentry S p (census z) := by
  let W := V.image Anonymous.strip
  have act (t) (ht : t∈W) : ∃ y : Anonymous, y.live g q f s M z ∧ y.P=p ∧ y.strip=t := by
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact ⟨y,live _ hy,same _ hy,rfl⟩
  obtain ⟨mem,price⟩ := h z p W act (nonempty.image _)
  refine ⟨mem,le_trans ?_ price⟩
  rw [←sum_fiberwise_of_maps_to (show ∀ y∈V, y.strip∈W from fun y hy => mem_image_of_mem _ hy)]
  apply sum_le_sum
  intro t ht
  obtain ⟨y,hy,e⟩ := mem_image.mp ht
  exact rlaneSum (fun _ m => live _ (mem_filter.mp m).1)
    (fun _ m => ⟨(mem_filter.mp m).2,same _ (mem_filter.mp m).1⟩) ⟨y,mem_filter.mpr ⟨hy,e⟩⟩

/-- The revised `Colors.combined`: live strips at their revised cost are paid by `rroll`. -/
theorem rcombined {V : Finset Anonymous} {S : Rolling.Step} {T : Table}
    (live : ∀ y∈V, y.live g q f s M z)
    (h : raccepts (n:=n) g q f s M S) (nn : good T) :
    (∑ y∈V, rcost s y * T y.P) ≤ rroll S T (census z) := by
  let W := V.image Anonymous.P
  have bill (p) (hp : p∈W) :
      p∈S.source ∧ (∑ y∈V.filter (fun y => y.P=p), rcost s y) ≤ rentry S p (census z) := by
    obtain ⟨y,hy,e⟩ := mem_image.mp hp
    exact rcoverLanes (fun _ m => live _ (mem_filter.mp m).1) (fun _ m => (mem_filter.mp m).2)
      ⟨y,mem_filter.mpr ⟨hy,e⟩⟩ h
  have sub : W⊆S.source := fun _ m => (bill _ m).1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=fun p => T p * rentry S p (census z))
    sub (fun p hp _ => mul_nonneg (nn _) (rentryNN S hp _)))
  rw [←sum_fiberwise_of_maps_to (show ∀ y∈V, y.P∈W from fun y hy => mem_image_of_mem _ hy)]
  apply sum_le_sum
  intro p hp
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (bill p hp).2 (nn _))
  rw [mul_sum]
  exact le_of_eq (sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2,mul_comm])

open CarrierAccept in
theorem rmenuSplit (e : Bool) (p z : Census) (A : Finset CarrierAccept.Shape) (ws : List Rolling.Block) :
    (∑ σ∈A, rlane e (unitOf σ) p z * menuMass ws σ) =
      ((ws.filter fun w => decide (shapeOf w∈A)).map fun w => rlane e w p z).sum := by
  induction ws with
  | nil => simp [menuMass]
  | cons w ws ih =>
    have split : (∑ σ∈A, rlane e (unitOf σ) p z * menuMass (w::ws) σ) =
        (if shapeOf w∈A then rlane e (unitOf (shapeOf w)) p z * massOf w else 0) +
          ∑ σ∈A, rlane e (unitOf σ) p z * menuMass ws σ := by
      simp only [menuMass,mul_add,sum_add_distrib,mul_ite,mul_zero]
      rw [sum_ite_eq]
    rw [split,ih]
    by_cases m : shapeOf w∈A
    · rw [if_pos m,List.filter_cons_of_pos (by simpa using m),List.map_cons,List.sum_cons,
        rlaneScale e w,mul_comm]
    · rw [if_neg m,List.filter_cons_of_neg (by simpa using m),zero_add]

open CarrierAccept in
/-- The revised `acceptsOf`: the same physical supply and numerical cover give `raccepts`. -/
theorem racceptsOf {d : ℕ} {Φ : CarrierAccept.Supply} {S : Rolling.Step}
    (sup : Supplies (n:=n) g q f d M Φ) (c : covers d Φ S) :
    raccepts (n:=n) g q f d M S := by
  intro z p U live ne
  obtain ⟨mem,bound⟩ := sup z p U live ne
  have pS : p∈S.source := c.2.1 p mem
  refine ⟨pS,?_⟩
  let A := U.image fun t : Colors.Strip => shapeOf t.block
  have unitNN (σ) (hσ : σ∈A) : 0 ≤ rlane (decide (d=32)) (unitOf σ) p (census z) := by
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hσ
    obtain ⟨y,hy,-,rfl⟩ := live t ht
    have v := (part_eq hy).1
    exact rlaneNN _ (w:=unitOf (shapeOf y.strip.block))
      ⟨v.1,v.2.1,v.2.2.1,zero_le_one,zero_le_one⟩ _ _
  have massNN : ∀ w∈S.menu p, 0 ≤ massOf w := fun w m =>
    mul_nonneg (S.valid p pS w m).2.2.2.1 (S.valid p pS w m).2.2.2.2
  have rowLe (σ : CarrierAccept.Shape) : rowMass (Φ.rows p) σ ≤ menuMass (S.menu p) σ := by
    by_cases h : ∃ r∈Φ.rows p, r.1=σ
    · obtain ⟨r,hr,rfl⟩ := h
      exact c.2.2 p mem r hr
    · push Not at h
      rw [rowMassZero h]
      exact menuMassNN massNN σ
  have entryEq : rentry S p (census z) =
      ((S.menu p).map fun w => rlane (decide (d=32)) w p (census z)).sum := by
    rw [rentry,c.1]
  calc (∑ t∈U, rlane (decide (d=32)) t.block p (census z))
      = ∑ σ∈A, ∑ t∈U.filter (fun t => shapeOf t.block=σ),
          rlane (decide (d=32)) t.block p (census z) :=
        (sum_fiberwise_of_maps_to (fun t ht => mem_image_of_mem _ ht) _).symm
    _ = ∑ σ∈A, rlane (decide (d=32)) (unitOf σ) p (census z) *
          ∑ t∈U.filter (fun t => shapeOf t.block=σ), massOf t.block := by
        refine sum_congr rfl fun σ _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun t ht => ?_
        rw [rlaneScale,(mem_filter.mp ht).2,mul_comm]
    _ ≤ ∑ σ∈A, rlane (decide (d=32)) (unitOf σ) p (census z) * rowMass (Φ.rows p) σ :=
        sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (bound σ) (unitNN σ hσ)
    _ ≤ ∑ σ∈A, rlane (decide (d=32)) (unitOf σ) p (census z) * menuMass (S.menu p) σ :=
        sum_le_sum fun σ hσ => mul_le_mul_of_nonneg_left (rowLe σ) (unitNN σ hσ)
    _ = (((S.menu p).filter fun w => decide (shapeOf w∈A)).map
          fun w => rlane (decide (d=32)) w p (census z)).sum :=
        rmenuSplit _ _ _ A _
    _ ≤ rentry S p (census z) := by
        rw [entryEq]
        refine ((List.filter_sublist).map _).sum_le_sum ?_
        intro x hx
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
        exact rlaneNN _ (S.valid p pS w hw) _ _

/-! ### Suffix tables -/

open CarrierRolled

/-- Backward rolling from date 36 with the revised operator. -/
def rrolled (L : ℕ → Rolling.Step) (d : ℕ) : Table :=
  if h : 36 ≤ d then endTable else rroll (L d) (rrolled L (d+4))
termination_by 36-d

theorem rrolledEnd (L : ℕ → Rolling.Step) {d : ℕ} (h : 36 ≤ d) : rrolled L d = endTable := by
  rw [rrolled,dif_pos h]

theorem rrolledStep (L : ℕ → Rolling.Step) {d : ℕ} (h : d<36) :
    rrolled L d = rroll (L d) (rrolled L (d+4)) := by
  rw [rrolled,dif_neg (by omega)]

/-- Terminal support: at 36 the table vanishes off the censuses `⟨k,0,h,0,0⟩`. -/
theorem endSupport (c : Census) (h : endTable c ≠ 0) :
    c = Rolling.terminal c.centers c.b := by
  by_contra e
  exact h (by rw [endTable,if_neg e])

theorem rrolledGoodBelow (L : ℕ → Rolling.Step) : ∀ k d : ℕ, 36-d≤k → good (rrolled L d) := by
  intro k
  induction k with
  | zero =>
    intro d h
    rw [rrolledEnd L (by omega)]
    exact endGood
  | succ k ih =>
    intro d h
    by_cases e : 36≤d
    · rw [rrolledEnd L e]
      exact endGood
    · rw [rrolledStep L (by omega)]
      exact rrollGood _ (ih (d+4) (by omega))

theorem rrolledGood (L : ℕ → Rolling.Step) (d : ℕ) : good (rrolled L d) :=
  rrolledGoodBelow L _ d le_rfl

/-- `step` with equality on every block date. -/
theorem rrolledSteps (L : ℕ → Rolling.Step) {s : ℕ} (h4 : s%4=0) (hs : s≤36) :
    ∀ d∈CarrierPaid.datesFrom s, ∀ a, rroll (L d) (rrolled L (d+4)) a ≤ rrolled L d a := by
  intro d m a
  have := CarrierPaid.datesFromMem h4 hs m
  rw [rrolledStep L (d:=d) (by omega)]

/-- The original step at 32: with the last flag, the table at 32 is the old one. -/
theorem rrolledLast (L : ℕ → Rolling.Step) (h : (L 32).last = true) : rrolled L 32 = rolled L 32 := by
  rw [rrolledStep L (by norm_num),rolledStep L (by norm_num),rrolledEnd L le_rfl,rolledEnd,
    rrollLast _ h]

theorem rrolledLeBelow (L : ℕ → Rolling.Step) : ∀ k d : ℕ, 36-d≤k → ∀ a, rrolled L d a ≤ rolled L d a := by
  intro k
  induction k with
  | zero =>
    intro d h a
    rw [rrolledEnd L (by omega),rolled,dif_pos (by omega)]
  | succ k ih =>
    intro d h a
    by_cases e : 36≤d
    · rw [rrolledEnd L e,rolled,dif_pos e]
    · rw [rrolledStep L (by omega),rolledStep L (by omega)]
      refine (rrollLe _ (rrolledGood L _) a).trans (Rolling.rollMono _ a fun p _ _ => ih (d+4) (by omega) p)

/-- The revised tables never exceed the old ones. -/
theorem rrolledLe (L : ℕ → Rolling.Step) (d : ℕ) (a : Census) : rrolled L d a ≤ rolled L d a :=
  rrolledLeBelow L _ d le_rfl a

/-! ### Cut tables by the number `ℓ` of named B labels -/

/-- The step with only the menu blocks that satisfy the admission `ℓ ≤ marks − early`. -/
def namedStep (ℓ : ℕ) (S : Rolling.Step) : Rolling.Step where
  last := S.last
  source := S.source
  menu p := (S.menu p).filter fun w => decide (ℓ ≤ w.marks - w.early)
  valid := fun p hp w hw => S.valid p hp w (List.mem_filter.mp hw).1

/-- The table at the cut `c` for `ℓ` named B labels. -/
def cutTable (L : ℕ → Rolling.Step) (ℓ c : ℕ) : Table := rroll (namedStep ℓ (L c)) (rrolled L (c+4))

theorem namedZero (S : Rolling.Step) : namedStep 0 S = S := by
  cases S
  simp only [namedStep,Nat.zero_le,decide_true,List.filter_true]

/-- `ℓ = 0` is the full table, the one fed to the preceding step. -/
theorem cutZero (L : ℕ → Rolling.Step) {c : ℕ} (h : c<36) : cutTable L 0 c = rrolled L c := by
  rw [cutTable,namedZero,rrolledStep L h]

theorem cutGood (L : ℕ → Rolling.Step) (ℓ c : ℕ) : good (cutTable L ℓ c) :=
  rrollGood _ (rrolledGood L _)

/-- More named labels, smaller table. -/
theorem cutAnti (L : ℕ → Rolling.Step) {ℓ ℓ' : ℕ} (le : ℓ ≤ ℓ') (c : ℕ) (a : Census) :
    cutTable L ℓ' c a ≤ cutTable L ℓ c a := by
  unfold cutTable rroll
  refine sum_le_sum fun p m => mul_le_mul_of_nonneg_left ?_ (rrolledGood L _ p)
  unfold rentry
  show ((((L c).menu p).filter (fun w => decide (ℓ' ≤ w.marks - w.early))).map
      fun w => rlane (L c).last w p a).sum ≤
    ((((L c).menu p).filter (fun w => decide (ℓ ≤ w.marks - w.early))).map
      fun w => rlane (L c).last w p a).sum
  have e : ((L c).menu p).filter (fun w => decide (ℓ' ≤ w.marks - w.early)) =
      (((L c).menu p).filter (fun w => decide (ℓ ≤ w.marks - w.early))).filter
        (fun w => decide (ℓ' ≤ w.marks - w.early)) := by
    rw [List.filter_filter]
    refine List.filter_congr fun w _ => ?_
    by_cases a : ℓ' ≤ w.marks - w.early
    · simp [a,le.trans a]
    · simp [a]
  rw [e]
  refine ((List.filter_sublist).map _).sum_le_sum ?_
  intro x hx
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hx
  exact rlaneNN _ ((L c).valid p m w (List.mem_filter.mp hw).1) _ _

theorem cutLe (L : ℕ → Rolling.Step) (ℓ : ℕ) {c : ℕ} (h : c<36) (a : Census) :
    cutTable L ℓ c a ≤ rrolled L c a := by
  rw [←cutZero L h]
  exact cutAnti L (Nat.zero_le ℓ) c a

open CarrierAccept in
/-- The supply rows that pass the admission `ℓ ≤ m − e`. -/
def Supply.named (ℓ : ℕ) (Φ : CarrierAccept.Supply) : CarrierAccept.Supply where
  source := Φ.source
  rows p := (Φ.rows p).filter fun r => decide (ℓ ≤ r.1.2.2.2.1 - r.1.2.2.2.2.1)
  valid := fun p hp r hr => Φ.valid p hp r (List.mem_filter.mp hr).1

open CarrierAccept in
theorem namedMenu (ℓ : ℕ) (Φ : CarrierAccept.Supply) (d : ℕ) (p : Census) :
    (namedStep ℓ (Φ.step d)).menu p = ((Supply.named ℓ Φ).rows p).map CarrierAccept.rowBlock := by
  show ((Φ.rows p).map CarrierAccept.rowBlock).filter _ = _
  rw [List.filter_map]
  rfl

open CarrierAccept in
/-- The per-Rolling.entry check of the named canonical step against the named supply, proved. -/
theorem namedCovers (ℓ : ℕ) (Φ : CarrierAccept.Supply) (d : ℕ) :
    covers d (Supply.named ℓ Φ) (namedStep ℓ (Φ.step d)) :=
  ⟨rfl,fun _ m => List.mem_toFinset.mpr m,
    fun p _ r _ => le_of_eq (by rw [namedMenu,CarrierAccept.rowBlockMass])⟩

#print axioms rlaneLe
#print axioms rlaneLast
#print axioms rlaneScale
#print axioms rrollMono
#print axioms rrollLe
#print axioms rrollLast
#print axioms gainEq
#print axioms rlaneSum
#print axioms rcombined
#print axioms racceptsOf
#print axioms endSupport
#print axioms rrolledGood
#print axioms rrolledSteps
#print axioms rrolledLast
#print axioms rrolledLe
#print axioms cutZero
#print axioms cutAnti
#print axioms cutLe
#print axioms namedCovers
end Coins.Account.SuffixBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
