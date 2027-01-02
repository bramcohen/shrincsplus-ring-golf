import Uniform2754TransportBottomDriverSame
import Uniform2754TransportBottomDriverDynamic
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
structure Config where
  m : Width
  pos : Place
  key : Menu.Answer
  policy : Bottom.EnvironmentData → Calls.Request
  fuel : ℕ
  again : List (Owner m)
  fs : List (Visit (physicalLayout m pos))
  sz : Sizes
  pg : Programs sz
  tp : Coins
  adv : Adversary sz
  setup : SetupAt m sz

namespace Config
variable (z : Config)
abbrev layout := physicalLayout z.m z.pos
abbrev actual := Success z.m z.pos z.key z.policy
abbrev good := successes z.m z.pos z.key z.policy z.fuel
abbrev Outcome := Cursor (Owner z.m) (Book z.m)
variable (T : Table) (out : z.Outcome) (h : z.actual T z.fuel out)
def menus := menusAt z.m z.pos z.key z.policy T z.fuel out h
def study := studyAt z.m z.pos z.key z.policy T z.fuel out h z.again z.fs
def cfg := z.setup (evidence z.policy T) out
  (z.layout.build (z.menus T out h) (z.study T out h)).excluded

def scheme (n : ℕ) :=
  let w := z.layout
  let a := z.menus T out h
  let u := z.study T out h
  let c := z.cfg T out h
  plan w a u (physicalDraw w a u T) c.1 (compile z.pg z.adv z.tp c.2) (gate w) (vacant w a u) n

def route (n : ℕ) : Exchange.Schedule Cell Menu.Answer n :=
  if r : ∃ y, z.actual T z.fuel y then z.scheme T _ r.choose_spec n
  else ⟨fun _ _ => none,fun _ _ _ _ => rfl,fun _ _ _ _ h => by contradiction⟩

theorem route_eq (n : ℕ) (h : z.actual T z.fuel out) :
    z.route T n = z.scheme T out h n := by
  have r : ∃ y, z.actual T z.fuel y := ⟨out,h⟩
  rw [route,dif_pos r]
  have eq := Option.some.inj (h.1.symm.trans r.choose_spec.1)
  subst out
  rfl

private theorem ext {C Y : Type} {n : ℕ} (p q : Exchange.Schedule C Y n)
    (e : ∀ d i, p.key d i = q.key d i) : p = q := by
  have eq := funext fun d => funext (e d)
  cases p; cases q
  simp only at eq
  cases eq
  rfl

include h in
theorem conserve (U : Table) (safe : AgreesOff z.layout T U (z.menus T out h) (z.study T out h))
    (n : ℕ) : U ∈ z.good ∧ z.route U n = z.route T n := by
  let w := z.layout
  let a := z.menus T out h
  let u := z.study T out h
  let x := original (w.build a u)
  have re := replay_data z.m z.pos z.key z.policy z.fuel z.again z.fs T out h x (admitted _) U
  have hu := @untouched
  simp only [mem_inter,surroundings_mem,historyPart,part,mem_filter,mem_univ,true_and] at re hu
  obtain ⟨g,known,m,sel⟩ := re (hu w (Bottom.base z.key T) T U (control z.m z.pos (evidence z.policy T))
    (Success.run z.m z.pos z.key z.policy T z.fuel out h) z.again z.fs safe)
  let c := z.menus U out g
  let v := z.study U out g
  have eq : (w.build a u).excluded = (w.build c v).excluded := fixed a (a':=c) m.loss
  have st : z.cfg U out g = z.cfg T out h := by
    unfold cfg
    rw [known,eq]
  simp only [good,successes,mem_filter,mem_univ,true_and]
  refine ⟨⟨out,g⟩,?_⟩
  rw [z.route_eq U out n g,z.route_eq T out n h]
  unfold scheme
  rw [st]
  apply ext
  intro d i
  let f := z.cfg T out h
  let t := compile z.pg z.adv z.tp f.2
  exact (congrArg (atStep w c v (gate w) (vacant w c v))
    (same_walk w a c u v m sel T U safe f.1 t d i.val).symm).trans
      (same_at w a c u v m sel _).symm

#print axioms conserve
end Config
end

namespace Config
variable (z : Config) (n : ℕ)

theorem unused (T : Table) (out : z.Outcome) (h : z.actual T z.fuel out)
    (k : Cell) (ne : ¬vacant z.layout (z.menus T out h) (z.study T out h) k)
    (d : Tape n) (i : Fin n) : (z.route T n).key d i ≠ some k := by
  rw [z.route_eq T out n h]
  intro eq
  let w := z.layout
  let a := z.menus T out h
  let u := z.study T out h
  let c := z.cfg T out h
  let t := compile z.pg z.adv z.tp c.2
  let state := walk w a u (physicalDraw w a u T) c.1 t (gate w) d i.val
  obtain ⟨_,_,_,_,_,_,_,ok,_⟩ := source w a u (gate w) (vacant w a u) state k eq
  exact ne ok

theorem open_region : Exchange.OpenOn z.good (fun T => z.route T n) := by
  intro T hT U keep
  simp only [good,successes,mem_filter,mem_univ,true_and] at hT
  obtain ⟨out,h⟩ := hT
  have he := @conserve
  simp only [good,successes,mem_filter,mem_univ,true_and] at he ⊢
  exact he z T out h U (fun k ne => keep k (z.unused n T out h k ne)) n

theorem coupling (reward : Table → ℚ) (cost : Table → Tape n → ℚ)
    (cover : ∀ T out (h : z.actual T z.fuel out) (d : Tape n) U,
      let w := z.layout
      let a := z.menus T out h
      let u := z.study T out h
      let c := z.cfg T out h
      let t := compile z.pg z.adv z.tp c.2
      AgreesOff w T U a u →
      Installed w a u (physicalDraw w a u T) c.1 t d U → reward U ≤ cost T d) :
    (∑ T ∈ z.good, ∑ _d : Tape n, reward T) ≤ ∑ T ∈ z.good, ∑ d, cost T d := by
  refine Exchange.compare z.good (fun T => z.route T n) (z.open_region n)
    reward (fun p => cost p.1 p.2) ?_
  intro T hT d U _ fixed installed
  simp only [good,successes,mem_filter,mem_univ,true_and] at hT
  obtain ⟨out,h⟩ := hT
  simp only [z.route_eq T out n h] at installed
  exact cover T out h d U (fun k ne => fixed k (z.unused n T out h k ne d)) installed

#print axioms coupling
end Config
end
end Uniform2754.Compiler.Tape
