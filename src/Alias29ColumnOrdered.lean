import Alias29ColumnPrepare
import Alias29ColumnSelect
namespace Alias29.Shortage.Final
open ShrincsGolf Alias29.Images OracleComp OracleSpec
open Short2755.Primary.RootGame.Alias29.External
open Short2755.Primary.RootGame.Alias29.External.Experiment
open scoped Classical
set_option maxRecDepth 14000
set_option exponentiation.threshold 10000
set_option maxHeartbeats 1000000
noncomputable section
attribute [local irreducible] book siteBook
variable {D : Finset Query} {A : Type}

structure SetupCore (D : Finset Query) (A : Type) (T E : Finset Query)
    (s : ShrincsGolfCandidate.Match.Shp)
    (P : T ⊆ D → Lower D → Placement D (Address s)) where
  sites : T ⊆ D
  roots : E ⊆ D
  plan : SecretKey → Startup.Plan A
  low : SecretKey → Lower D
  fresh : ∀ sk, Clear D (plan sk)
  fixed : ∀ sk x y, Agree x y → (low sk).leaves y = (low sk).leaves x
  schedule : ∀ sk, Schedule s (P sites (low sk))

abbrev Setup (D : Finset Query) (A : Type) := SetupCore D A siteBook book (tr 3) physical

variable (w : Setup D A)
def search : Search D where
  order := ⟨fun sk => (w.schedule sk).left,fun sk =>
    placement (Tree.projected (w.plan sk)) w.roots (stable_pair (w.fresh sk))⟩
  addresses sk := physical w.sites (w.low sk)
  plan z := (w.schedule z.1).plan z.2

theorem held (sk : SecretKey) (x : D → Ans) (a : Ans) :
    project (physical w.sites (w.low sk)) (replace w.roots (w.fresh sk) x a) =
    observe (physical w.sites (w.low sk)) x := by
  let y := replace w.roots (w.fresh sk) x a
  have e : Agree x y := by
    intro d hd
    apply dif_neg
    rintro ⟨j,eq⟩
    apply hd
    rw [←eq]
    exact final_mem _
  apply congrArg (assign (tr 3))
  funext j
  change y (wireAddress w.sites ((w.low sk).leaves y) j) = x (wireAddress w.sites ((w.low sk).leaves x) j)
  rw [w.fixed sk x y e]
  apply e
  exact disjoint (Site.inside (addressOK _ _))

theorem linked : (search w).Linked := by
  apply Search.linked
  intro z v a
  let x := (w.schedule z.1).left.install z.2 v
  have eq : (search w).tape z v a = observe (physical w.sites (w.low z.1)) x :=
    held w z.1 x a
  rw [eq]
  exact (w.schedule z.1).coverage z.2 v
#print axioms linked
end
end Alias29.Shortage.Final
