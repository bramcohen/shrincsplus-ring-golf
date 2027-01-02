import Uniform2754TransportBottomDriverOuterGroups
namespace Uniform2754.Compiler.Tape
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active
open Uniform2754.Calls (Width)
open Uniform2754.Calls.Wire (Place)
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins execute)
open scoped Classical
open Finset
noncomputable section
set_option linter.constructorNameAsVariable false
set_option exponentiation.threshold 10000
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000
section
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
open Channel

structure Scene where
  z : Config
  source : Data → z.Outcome → (Owner z.m × Coord → Finset Label) → Channel z.sz (Owner z.m × Coord)
  game : Game _root_.Alias29.Digest.Answer
  dist : ProbComp (Option _root_.Alias29.Digest.Answer)
  law : 𝒮[accDist (config game)] = 𝒮[dist]
  quiet : game.oth = pure false
namespace Scene
variable (x : Scene) (q : ℕ) (r : Starts) (H : DigTab)
def supply : Supply := ⟨(config x.game).r0Dist,x.dist⟩
def capped : Config := { x.z with adv := underCap x.z.adv q }
def useAt : Config := { x.capped q with setup := fun a o l =>
  ((x.source a o l).responding frame H (opening (config x.game) r H),(x.z.setup a o l).2) }
variable (T : Table) (o : x.z.Outcome) (h : x.z.actual T x.z.fuel o)
def channelAt :=
  x.source (evidence x.z.policy T) o
    (x.z.layout.build (x.z.menus T o h) (x.z.study T o h)).excluded
variable (L : ℕ) (perm : permitted q L) (w : Row)
def here (perm : permitted q L) : MiddleBlock q L w :=
  (x.capped q).block T o h (x.channelAt T o h) x.game w L x.z.adv x.dist rfl perm x.law x.quiet
theorem represents (perm : permitted q L) :
    (x.useAt q r H).Represents T r H (x.here q T o h L w perm) := by
  exact ⟨o,h,x.channelAt T o h,x.z.adv,rfl,perm,rfl,rfl⟩
def idle : MiddleBlock q L w where
  sz := x.z.sz
  Index := Empty
  SetupType := Unit
  layout := ⟨Empty.elim,Empty.elim,fun i => Empty.elim i⟩
  menu := Empty.elim
  initial := ⟨fun _ _ _ _ => default,fun _ _ => default,fun _ => default,
    ⟨fun _ => none,fun _ _ _ _ => ()⟩,(),0,fun _ => False⟩
  extra := fun _ _ => (0,0,⟨0,by decide⟩)
  task := .done false
  channel := ⟨fun _ _ _ => false,fun _ _ _ _ => none,fun _ _ _ _ => 0,fun _ _ _ => 0⟩
  game := x.game
  dist := x.dist
  law := x.law
  safe := trivial
  quiet := x.quiet
#print axioms represents
end Scene

end Outer
end

open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External
open Projection Stopped Stopped.Reader
open _root_.Alias29.TableRun
open Windows RateAudit Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp.EvalDist
open scoped ENNReal
namespace Outer
open Channel

namespace Scene
variable (x : Scene) (q : ℕ) (T : Table) (L : ℕ) (w : Row) (perm : permitted q L)
def pack (perm : permitted q L) : MiddleBlock q L w :=
  if h : ∃ o, x.z.actual T x.z.fuel o then x.here q T _ h.choose_spec L w perm
  else x.idle q L w
def driver (t : Tape q) := (x.pack q T (2^40) tightO (.inl rfl)).player t
theorem game_eq : (x.pack q T L w perm).game = x.game := by
  unfold pack
  split <;> rfl
theorem dist_eq : (x.pack q T L w perm).dist = x.dist := by
  unfold pack
  split <;> rfl
theorem driver_eq (t : Tape q) : x.driver q T t = (x.pack q T L w perm).player t := by
  unfold driver pack
  split <;> rfl
variable (r : Starts) (H : DigTab)
def hit (t : Tape q) :=
  signal x.game ((x.pack q T (2^40) tightO (.inl rfl)).terminal t r H)
theorem both (δ : Dig) (A : Adv Salt Message _root_.Alias29.Digest.Answer)
    (i j : ℕ) (c : Projection.View) (a : q ≤ i) (b : q ≤ j) :
    erun δ r H A q i c = erun δ r H A q j c := by
  induction q generalizing A i j c with
  | zero => cases A <;> rfl
  | succ q ih =>
    cases A with
    | done => rfl
    | hq => exact ih _ i j _ (by omega) (by omega)
    | other k =>
      rw [erun,erun,ih k i j c (by omega) (by omega)]
    | sign =>
      cases i with
      | zero => omega
      | succ i =>
        cases j with
        | zero => omega
        | succ j => exact ih _ i j _ (by omega) (by omega)
theorem hit_iff (t : Tape q) : x.hit q T r H t ↔
    signal (x.pack q T L w perm).game ((x.pack q T L w perm).terminal t r H) := by
  unfold hit MiddleBlock.terminal
  rw [game_eq,game_eq,←driver_eq,←driver_eq]
  rcases perm with e|⟨e,h⟩
  · subst L; rfl
  · subst L
    rw [both q r H _ _ (2^40) q _ h le_rfl]
theorem covered (h : T ∈ (x.useAt q r H).good) :
    (x.useAt q r H).Represents T r H (x.pack q T L w perm) := by
  simp only [Config.good,useAt,capped,successes,mem_filter,mem_univ,true_and] at h
  have k : ∃ o, x.z.actual T x.z.fuel o := h
  unfold pack
  rw [dif_pos k]
  exact x.represents q r H T _ k.choose_spec L w perm
#print axioms covered
#print axioms hit_iff
end Scene

end Outer
end
end Uniform2754.Compiler.Tape
