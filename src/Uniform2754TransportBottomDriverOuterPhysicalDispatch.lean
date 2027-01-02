import Uniform2754TransportBottomDriverOuterPhysicalOther
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open ShrincsGolf (Message)
open Projection
namespace Fresh

open ShrincsGolf
open _root_.Uniform2754.Compiler
open _root_.Uniform2754.Menu (Label)
attribute [local irreducible] msg frame tab
section
section
section
section
variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer) (x : E → Scene)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services
variable (z : Network) (Q : ℕ) (U : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2)) (b : FibTab)
set_option maxRecDepth 950
variable (g : _root_.Uniform2754.Compiler.History z.sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256)
set_option maxHeartbeats 500000

theorem payload_eq :
    (((z.substitute g).machine (Q-2) U).channels U Q d).payload =
      ((z.machine (Q-2) U).channels U Q d).payload := by
  funext es m v y
  exact congrFun (congrFun (congrFun (z.same_issue (Q-2) U g) es) m) y
theorem other_eq (q : Query) (h : frame q = none) (es : _root_.Uniform2754.Compiler.History z.sz)
    (v : _root_.Uniform2754.Compiler.View (Empty × Coord)) :
    (((z.substitute g).machine (Q-2) U).channels U Q d).other es q v =
      ((z.machine (Q-2) U).channels U Q d).other es q v :=
  z.same_other (Q-2) U d g frame es q h
end

variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer) (x : E → Scene)
open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services
variable (z : Network) (Q : ℕ) (U : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2)) (b : FibTab)
set_option maxRecDepth 950
variable (g : _root_.Uniform2754.Compiler.History z.sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256)
set_option maxHeartbeats 500000




def varied (c : Channel sz D) (f : _root_.Uniform2754.Compiler.History sz → Query →
    _root_.Uniform2754.Compiler.View D → Option _root_.Alias29.Digest.Answer → BitVec 256) := { c with fiber := f }
theorem vary (c a : Channel sz D) (u : D → _root_.Uniform2754.Menu.Label) (pg : Raw sz Bool)
    (gr : a.grant = c.grant) (pl : a.payload = c.payload)
    (ot : ∀ q, frame q = none → ∀ es v, a.other es q v = c.other es q v) :
    a.project u pg = (varied c a.fiber).proj u frame pg := by
  refine Eq.trans ?_ (proj_eq (varied c a.fiber) u pg).symm
  exact shadow a (varied c a.fiber) u pg gr pl ot (fun _ _ _ _ _ _ _ => rfl)
end

variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer) (x : E → Scene)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services
variable (z : Network) (Q : ℕ) (U : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2)) (b : FibTab)
set_option maxRecDepth 950
variable (g : _root_.Uniform2754.Compiler.History z.sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256)
set_option maxHeartbeats 500000


def altChannel := varied ((z.machine (Q-2) U).channels U Q d)
    (((z.substitute g).machine (Q-2) U).channels U Q d).fiber

theorem no_grant (a : Engine) (Y : Table) (n : ℕ) (d : _root_.Uniform2754.Compiler.Tape (n-2)) :
    (a.channels Y n d).grant = fun _ _ _ => false := rfl
theorem route (u : Empty × Coord → _root_.Uniform2754.Menu.Label) (pg : Raw z.sz Bool) :
    (((z.substitute g).machine (Q-2) U).channels U Q d).project u pg =
      (altChannel z Q U d g).proj u frame pg :=
  vary ((z.machine (Q-2) U).channels U Q d) (((z.substitute g).machine (Q-2) U).channels U Q d) u pg
    ((no_grant ((z.substitute g).machine (Q-2) U) U Q d).trans (no_grant (z.machine (Q-2) U) U Q d).symm)
    (payload_eq z Q U d g) (other_eq z Q U d g)
end

variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer) (x : E → Scene)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services
variable (z : Network) (Q : ℕ) (U : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2)) (b : FibTab)
set_option maxRecDepth 950
variable (g : _root_.Uniform2754.Compiler.History z.sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256)
set_option maxHeartbeats 500000


def sampled (es : _root_.Uniform2754.Compiler.History z.sz) (k : Query) (y : Option _root_.Alias29.Digest.Answer) :=
  takeAt (frame k) b y (z.fallback.digest es k y)



variable (G : FibTab → _root_.Uniform2754.Compiler.History z.sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256)
def respects := ∀ (i j : FibTab) s l k, frame k = some (s,l) → ∀ es y, i ((s,l),y) = j ((s,l),y) → G i es k y = G j es k y

theorem diverse (c : Channel sz D) (F : FibTab → Channel sz D)
    (hp : ∀ (i j : FibTab) s l k, frame k = some (s,l) → ∀ es v y, i ((s,l),y) = j ((s,l),y) →
      (F i).fiber es k v y = (F j).fiber es k v y) :
    Public (fun i => varied c (F i).fiber) where
  gr _ _ := rfl
  pl _ _ := rfl
  ot _ _ := rfl
  fb := hp
theorem adapted_public (hp : respects z G) : Public (fun i => altChannel z Q U d (G i)) :=
  diverse ((z.machine (Q-2) U).channels U Q d)
    (fun i => (((z.substitute (G i)).machine (Q-2) U).channels U Q d))
    (fun i j s l k h es _ y he => hp i j s l k h es y he)
end

section
variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer) (x : E → Scene)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services
variable (z : Network) (Q : ℕ) (U : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2)) (b : FibTab)
set_option maxRecDepth 950
variable (g : _root_.Uniform2754.Compiler.History z.sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256)
set_option maxHeartbeats 500000


def getPlayer (a : Channel.Branch sz D) := (a [] (fun _ => false)).player
theorem rawDriver (a : Engine) (U : Table) (Q : ℕ) (d : _root_.Uniform2754.Compiler.Tape (Q-2)) :
    a.driver U Q d = getPlayer ((a.channels U Q d).project (a.meter U).x a.c.tree) := rfl
theorem same_x (z : Network) (q : ℕ) (U : Table) : ((z.machine q U).meter U).x = zeroLabel := rfl
theorem same_tree (z : Network) (q : ℕ) (U : Table) : (z.machine q U).c.tree =
    compile z.c.pg (underCap z.c.adv q) z.c.tp z.c.pk := rfl
theorem pure_route :
    ((z.substitute g).machine (Q-2) U).driver U Q d =
      let a := z.machine (Q-2) U
      ((altChannel z Q U d g).proj (a.meter U).x frame a.c.tree [] (fun _ => false)).player := by
  rw [rawDriver,same_x,same_tree]
  simp only [Network.substitute]
  exact congrArg getPlayer (route z Q U d g zeroLabel (compile z.c.pg (underCap z.c.adv (Q-2)) z.c.tp z.c.pk))
end

section
variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer) (x : E → Scene)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services
variable (z : Network) (Q : ℕ) (U : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2)) (b : FibTab)
set_option maxRecDepth 950
variable (g : _root_.Uniform2754.Compiler.History z.sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256)
set_option maxHeartbeats 500000


variable (G : FibTab → _root_.Uniform2754.Compiler.History z.sz → Query → Option _root_.Alias29.Digest.Answer → BitVec 256)
def direct (i : FibTab) := ((z.substitute (G i)).machine (Q-2) U).driver U Q d
theorem public_direct (hp : respects z G) : PublicPlayer (direct z Q U d G) := by
  let a := z.machine (Q-2) U
  exact ⟨z.sz,Empty × Coord,_,adapted_public z Q U d G hp,(a.meter U).x,a.c.tree,
    funext fun i => pure_route z Q U d (G i)⟩
theorem respects_sampled : respects z (sampled z) := by
  intro i j s l k h es y he
  exact take_eq _ i j s l h y (z.fallback.digest es k y) he
theorem public_sample : PublicPlayer (direct z Q U d (sampled z)) :=
  public_direct z Q U d (sampled z) (respects_sampled z)
end

variable {sz : Sizes} {D : Type}

open _root_.Uniform2754.Compiler.Tape.Outer
open _root_.Uniform2754.Menu.Transport (Table original)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord Accepted)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout
open _root_.Uniform2754.Compiler.Tape (gate)
set_option backward.isDefEq.respectTransparency false

open Stopped.Reader
open _root_.Uniform2754.Compiler.Tape (fair meanOf)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services (mean mean_nn Family)
open _root_.Uniform2754.Compiler.Tape (fair)
variable {E : Type} [Fintype E] (ξ : Law E) (dec : E → BitVec 256 → Option Answer) (x : E → Scene)

open _root_.Uniform2754.Compiler.Tape.Outer.Joint.Services
variable {Q : ℕ} (z : Dispatch Q) (b : FibTab)
def adapter (x : Network) (j : FibTab) := x.substitute (sampled x j)
theorem seen_unchanged (w : Network) (r : _root_.Uniform2754.Compiler.History w.sz → Query →
    Option _root_.Alias29.Digest.Answer → BitVec 256) (Q : ℕ) (U : Table) :
    (w.substitute r).seen Q U = w.seen Q U := by
  funext p
  apply propext
  simp only [Network.seen,actualMask,Joint.Services.bits,_root_.Uniform2754.Compiler.Tape.Config.good,Joint.Services.core,
    _root_.Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active.successes,
    Network.start,Network.specs,Network.rows,Network.runtime,Network.substitute]
def plugged : Dispatch Q where
  select R k := adapter (z.select R k) b
  exterior R U t k := congrArg (fun x => adapter x b) (z.exterior R U t k)
  consistent R U t k := by
    simp only [adapter,seen_unchanged]
    exact z.consistent R U t k
theorem applied (T : Table) : (plugged z b).applyAt T = adapter (z.applyAt T) b := by
  unfold Dispatch.applyAt Dispatch.status
  simp only [plugged,adapter,seen_unchanged]
theorem actor (U : Table) (d : _root_.Uniform2754.Compiler.Tape (Q-2)) :
    (((plugged z b).applyAt U).machine (Q-2) U).driver U Q d =
      direct (z.applyAt U) Q U d (sampled (z.applyAt U)) b := by
  rw [applied]
  rfl
end Fresh
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
