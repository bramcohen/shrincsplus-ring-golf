import Uniform2754TransportBottomDriverOuterServicePanel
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
section
section
variable {sz : Sizes} {D K A : Type} {n : ℕ}
variable (m : Width) (p : Place) (a : Owner m → Accepted) (u : Setup (Owner m) A)
    (T : Table) (s : Service sz (Owner m × Coord)) (d : Tape n)
    (choice : Route sz) (fallback : Replies sz) (parts : Panel sz)
def actual (t : Raw sz Bool) : Run :=
  ⟨sz, Owner m × Coord, installed m p a u T s d choice fallback parts, t,
    original ((physicalLayout m p).build a u)⟩
theorem stepAt (included : parts p = some (portion m p a u T s d)) (state : Session sz)
    (hlen : state.2.length < n) (e : View Empty) :
    Run.compatible (installed m p a u T s d choice fallback parts)
      (joined fallback choice parts).plain state
      (grantView s.grant state (original ((physicalLayout m p).build a u))) e := by
  rcases state with ⟨b,es⟩
  cases b with
  | done => trivial
  | ask q k =>
    intro _
    exact joined_read m p a u T s d choice fallback parts es included q hlen
  | sign msg k =>
    exact joined_sign m p a u T s d choice fallback parts es included msg
theorem matched (included : parts p = some (portion m p a u T s d)) (t : Raw sz Bool) :
    Run.Meets (actual m p a u T s d choice fallback parts t)
      ((joined fallback choice parts).driver t) n := by
  let w := physicalLayout m p
  let x := original (w.build a u)
  let g := installed m p a u T s d choice fallback parts
  refine ⟨sz, Owner m × Coord,Empty,g,(joined fallback choice parts).plain,t,x,Empty.elim,rfl,rfl,?_⟩
  intro i hi l r _
  have hlen : (l.state i).2.length < n := lt_of_le_of_lt (current g t x i).1 hi
  have eq : l.view i = grantView s.grant (l.state i) x :=
    revealed w a u (physicalDraw w a u T) (taped (suppliedService m p s choice fallback parts)
      (gate w) d) t x i
  rw [eq]
  exact stepAt m p a u T s d choice fallback parts included (l.state i) hlen _
end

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
end

variable {sz : Sizes} {D K A : Type} {n : ℕ}
theorem dropped (p : Place) (x y : Panel sz) (h : ∀ q, q ≠ p → x q = y q) :
    omitRow x p = omitRow y p := by
  funext q
  by_cases e : q = p
  · subst q; simp only [omitRow,Function.update_self]
  simp only [omitRow,Function.update_of_ne e,h q e]
variable (c : Common sz) (ss : Place → Spec sz) (d : Tape n)
def assemble (r : Place → Table) : Panel sz := fun p => entry c (ss p) p (r p) d
def family (p : Place) (r : Place → Table) := mounted c (ss p) p (assemble c ss d r)
def bits (p : Place) := (core c (ss p) p).good
theorem fitting (p : Place) (r : Place → Table) :
    (family c ss d p r).good = bits c ss p := by rfl
theorem freeze (p : Place) (r : Place → Table) (b : Table) :
    Adaptive.frozen (family c ss d) b p r = family c ss d p r := by
  have h : omitRow (assemble c ss d (Function.update r p b)) p = omitRow (assemble c ss d r) p := by
    apply dropped
    intro q hq
    simp only [assemble,Function.update_of_ne hq]
  simp only [Adaptive.frozen,family,mounted,suppliedService,h]
def commonRun (r : Place → Table) :=
  (joined c.fallback c.choice (assemble c ss d r)).driver c.tree
theorem supplied (r : Place → Table) (b : Table) (p : Place) :
    let cfg := Adaptive.frozen (family c ss d) b p r
    ∀ y h, Run.Meets (Adaptive.machineView d cfg (r p) y h) (commonRun c ss d r) n := by
  rw [freeze]
  exact serves c (ss p) p (r p) d _ rfl
#print axioms supplied
theorem global_rate (b : Table) (k : Place → Prop) :
    let g := family c ss d
    let ok := bits c ss
    let S := fiber (vector ok) k
    (∑ r ∈ S, Adaptive.loss ok g b d r) / S.card ≤
      (∑ r ∈ S, ∑ i, Adaptive.price ok g b d r i) / S.card := by
  refine Adaptive.from_calls (bits c ss) (family c ss d) b d k (fitting c ss d) ?_ ?_
  · intro r _
    exact ⟨commonRun c ss d r,fun p _ => supplied c ss d r b p⟩
  intro r p q h
  exact h
end Services
end Joint
end Outer
end
end Uniform2754.Compiler.Tape
