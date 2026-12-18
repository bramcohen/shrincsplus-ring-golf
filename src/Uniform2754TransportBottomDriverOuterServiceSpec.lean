import Uniform2754TransportBottomDriverOuterServiceMeet
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
set_option linter.constructorNameAsVariable false
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
namespace Joint
namespace Services
variable {sz : Sizes} {D K A : Type} {n : ℕ}
structure Common (sz : Sizes) where
  pg : Programs sz
  adv : Adversary sz
  tp : Coins
  pk : PublicKey
  choice : Route sz
  fallback : Replies sz
def Common.tree (c : Common sz) := compile c.pg c.adv c.tp c.pk
structure Spec (sz : Sizes) where
  m : Width
  key : Menu.Answer
  policy : Bottom.EnvironmentData → Calls.Request
  fuel : ℕ
  again : List (Owner m)
  visits : ∀ p : Place, List (Visit (physicalLayout m p))
  src : Data → Cursor (Owner m) (Book m) → (Owner m × Coord → Finset Label) → Service sz (Owner m × Coord)
variable (c : Common sz) (s : Spec sz) (p : Place)
def core : Config :=
  ⟨s.m,p,s.key,s.policy,s.fuel,s.again,s.visits p,sz,c.pg,c.tp,c.adv,
    fun e o f => (s.src e o f,c.pk)⟩
def mounted (parts : Panel sz) : Config :=
  {core c s p with setup := fun e o f =>
    (suppliedService s.m p (s.src e o f) c.choice c.fallback parts,c.pk)}
variable (T : Table) (d : Tape n)
def readout (y : (core c s p).Outcome) (h : (core c s p).actual T s.fuel y) :=
  let b := core c s p
  portion s.m p (b.menus T y h) (b.study T y h) T (b.cfg T y h).1 d
def entry := if h : ∃ y, (core c s p).actual T s.fuel y then
    some (readout c s p T d h.choose h.choose_spec)
  else none
theorem recorded (y : (core c s p).Outcome) (h : (core c s p).actual T s.fuel y) :
    entry c s p T d = some (readout c s p T d y h) := by
  have r : ∃ y, (core c s p).actual T s.fuel y := ⟨y,h⟩
  rw [entry,dif_pos r]
  have e := Option.some.inj (h.1.symm.trans r.choose_spec.1)
  subst y
  rfl
#print axioms recorded
theorem serves (parts : Panel sz) (incl : parts p = entry c s p T d)
    (y : (mounted c s p parts).Outcome)
    (h : (mounted c s p parts).actual T (mounted c s p parts).fuel y) :
    Run.Meets (Adaptive.machineView d (mounted c s p parts) T y h)
      ((joined c.fallback c.choice parts).driver c.tree) n := by
  let b := core c s p
  exact matched s.m p (b.menus T y h) (b.study T y h) T (b.cfg T y h).1 d
    c.choice c.fallback parts (incl.trans (recorded c s p T d y h)) c.tree
#print axioms serves
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
