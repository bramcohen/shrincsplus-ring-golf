import Uniform2754TransportBottomDriverConserve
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
