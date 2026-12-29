import Uniform2754ChainThreeOpening
import Uniform2754ChainThreeNamedSites

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Three-grid brief **NamedPrice**, algebra layer
(`docs/reduction/ThreeGridLeanPlan.md`, NamedPrice row; `docs/reduction/Uniform2754WorkerThreeFirstUse.md`
§3 "Named roles" and "Where to average"). It joins the opening fold (`Opening.fold`,
`Opening.rowValue`) to the joint polynomial of `NamedPoly`, and to the site caps of `NamedSites`.

* `avgFold`: the target average of a fold whose label factors depend on the target `y` only on a
  label set `S` (the three named labels) is the fold of the joint mean
  `avg_y ∏_{i ∈ S} r y i (a i)` against the fixed factors of the other labels. The mean is of the
  product, not a product of means (FirstUse §3 "Where to average").
* `avgClass`: a function of the class of a 12-bit target averages to the class-weighted sum
  `∑_c classCnt c / 256 · φ c`.
* Lane form of the polynomial. `laneFactor c r l` is a role's factor in lane `l`: 1 when idle
  (`none`), `cap/2048` in B, C, D, and 0 in `a` and `centered` (A is excluded by honest first
  use). `roleSum` gives `NamedPoly.role` as `∑_l laneFactor · mono l`, `shapesEq` gives the three
  shapes `2^g ∏_j role`, and `namedExpand` gives `NamedPoly.named` as the sum over shapes and
  lane triples of `joint s l · ∏_j mono (l j)`. So the coefficient of `B^x C^y D^z` is the sum of
  `joint` over the lane triples with those counts, the shift the census update makes.
* `jointAvg`: `joint s l` is the target average of `2^g ∏_j laneFactor (classOf Y)`.
  `laneSites`: for every 12-bit target, `laneFactor (classOf Y) r` in B, C, D is the site cap
  `laneCap Y f r / 2048` (`NamedSites.capsEq`).

No hypotheses.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option Elab.async false

namespace Grant
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins.Account Coins.Account.CarrierPaid
namespace Project
open Reentry.Uniform2754.HighSource
open Rolling
namespace Opening
namespace NamedFold
variable {n : ℕ}

/-- The target mean of a fold whose label factors depend on the target only on `S`. -/
theorem avgFold {Y : Type} [Fintype Y] (S : Finset (Fin n)) (H : Fin n → Bool)
    (r : Y → Fin n → Lane → ℚ) (r0 : Fin n → Lane → ℚ) (same : ∀ y, ∀ i ∉ S, r y i = r0 i)
    (f : Census → ℚ) :
    avg (fun y => fold n H (r y) f) =
      ∑ a ∈ startSet H, avg (fun y => ∏ i ∈ S, r y i (a i)) *
        ((∏ i ∈ Sᶜ, r0 i (a i)) * f (Coins.Account.census a)) := by
  simp_rw [foldEq]
  unfold avg
  rw [sum_comm, sum_div]
  refine sum_congr rfl fun a _ => ?_
  have e : ∀ y, (∏ i, r y i (a i)) = (∏ i ∈ S, r y i (a i)) * ∏ i ∈ Sᶜ, r0 i (a i) := by
    intro y
    rw [← prod_mul_prod_compl S]
    congr 1
    exact prod_congr rfl fun i hi => by rw [same y i (mem_compl.mp hi)]
  simp_rw [e, mul_assoc]
  rw [← sum_mul]
  ring

/-- A class function of a 12-bit target averages to the class-weighted sum. -/
theorem avgClass (φ : Fin 9 → ℚ) :
    avg (fun Y : Fin 4096 => φ (NamedSites.classOf Y.val)) =
      ∑ c, (NamedPoly.classCnt c : ℚ) / 256 * φ c := by
  rw [← NamedPoly.classAvg]
  unfold avg
  have split : (∑ Y : Fin 4096, φ (NamedSites.classOf Y.val)) =
      ∑ x : Fin 256, ∑ l : Fin 16, φ (NamedSites.classOf (l.val + 16 * x.val)) := by
    rw [← Fintype.sum_prod_type']
    exact (Fintype.sum_equiv (finProdFinEquiv (m := 256) (n := 16)) _ _ fun p => rfl).symm
  have cls : ∀ x : Fin 256, ∀ l : Fin 16,
      NamedSites.classOf (l.val + 16 * x.val) = NamedPoly.classIdx x := by
    intro x l
    unfold NamedSites.classOf
    have := l.isLt
    have := x.isLt
    have e : (l.val + 16 * x.val) / 16 % 256 = x.val := by omega
    exact congrArg NamedPoly.classIdx (Fin.ext e)
  rw [split]
  simp_rw [cls, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_sum]
  push_cast
  ring

/-! ### Lane form of the joint polynomial -/

/-- A role's factor in one lane: idle 1, `cap/2048` in B, C, D, and 0 in `a` and `centered`. -/
def laneFactor (c : Fin 9) (r : Fin 5) : Lane → ℚ
  | .none => 1
  | .b => (NamedPoly.capB c r : ℚ) / 2048
  | .c => (NamedPoly.capC c r : ℚ) / 2048
  | .d => (NamedPoly.capD c r : ℚ) / 2048
  | _ => 0

/-- The monomial a lane adds: the census shift of `update`. -/
def mono (B C D : ℚ) : Lane → ℚ
  | .none => 1
  | .b => B
  | .c => C
  | .d => D
  | _ => 0

def lanes4 : Finset Lane := {.none, .b, .c, .d}

theorem roleSum (c : Fin 9) (r : Fin 5) (B C D : ℚ) :
    NamedPoly.role c r B C D = ∑ l ∈ lanes4, laneFactor c r l * mono B C D l := by
  simp [lanes4, laneFactor, mono, NamedPoly.role]
  ring

/-- Script `SHAPES`: the roles of far, middle and near in each shape. -/
def shapeRole : Fin 3 → Fin 3 → Fin 5 := ![![0, 2, 4], ![1, 2, 3], ![1, 2, 4]]
/-- Script `idle = ROLES[near][0] // 2`, the factor `2^g`. -/
def shapeIdle : Fin 3 → ℚ := ![2, 1, 2]

theorem shapesEq (c : Fin 9) (B C D : ℚ) :
    NamedPoly.shapes c B C D =
      ∑ s : Fin 3, shapeIdle s * ∏ j : Fin 3, NamedPoly.role c (shapeRole s j) B C D := by
  simp [NamedPoly.shapes, Fin.sum_univ_three, Fin.prod_univ_three, shapeIdle, shapeRole]
  ring

/-- The joint coefficient of shape `s` and lane triple `l`. -/
def joint (s : Fin 3) (l : Fin 3 → Lane) : ℚ :=
  ∑ c, (NamedPoly.classCnt c : ℚ) / 256 * (shapeIdle s * ∏ j, laneFactor c (shapeRole s j) (l j))

/-- `NamedPoly.named` as a sum over shapes and lane triples. -/
theorem namedExpand (B C D : ℚ) :
    NamedPoly.named B C D = ∑ s : Fin 3, ∑ l ∈ Fintype.piFinset (fun _ : Fin 3 => lanes4),
      joint s l * ∏ j, mono B C D (l j) := by
  unfold NamedPoly.named joint
  simp_rw [shapesEq, roleSum, prod_univ_sum, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun c _ => ?_
  rw [prod_mul_distrib]
  ring

/-- The joint coefficient is the target average of the shape's product. -/
theorem jointAvg (s : Fin 3) (l : Fin 3 → Lane) :
    joint s l = avg (fun Y : Fin 4096 =>
      shapeIdle s * ∏ j, laneFactor (NamedSites.classOf Y.val) (shapeRole s j) (l j)) :=
  (avgClass fun c => shapeIdle s * ∏ j, laneFactor c (shapeRole s j) (l j)).symm

/-- In B, C and D the lane factor is the site cap of the target. -/
theorem laneSites (Y : ℕ) (hY : Y < 4096) (r : Fin 5) :
    laneFactor (NamedSites.classOf Y) r .b = (NamedSites.laneCap Y 0 r : ℚ) / 2048 ∧
    laneFactor (NamedSites.classOf Y) r .c = (NamedSites.laneCap Y 4 r : ℚ) / 2048 ∧
    laneFactor (NamedSites.classOf Y) r .d = (NamedSites.laneCap Y 8 r : ℚ) / 2048 := by
  obtain ⟨b, c, d⟩ := NamedSites.capsEq Y hY r
  simp only [laneFactor, b, c, d, and_self]

end NamedFold
end Opening
end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three

open Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
#print axioms Grant.Project.Opening.NamedFold.avgFold
#print axioms Grant.Project.Opening.NamedFold.avgClass
#print axioms Grant.Project.Opening.NamedFold.roleSum
#print axioms Grant.Project.Opening.NamedFold.shapesEq
#print axioms Grant.Project.Opening.NamedFold.namedExpand
#print axioms Grant.Project.Opening.NamedFold.jointAvg
#print axioms Grant.Project.Opening.NamedFold.laneSites
