import Uniform2754TransportBottomDriverResample
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A D : Type} {n : ℕ}
variable (p : Service sz D) (t : Raw sz Bool) (x : D → Label)
def Active : Raw sz Bool → Prop
 | .done _ => False
 | _ => True
theorem current (j : ℕ) :
  let s := ((p.machine t).run x j).1
  s.2.length ≤ j ∧ (Active s.1 → s.2.length = j) := by
 induction j with
 | zero => exact ⟨Nat.le_refl _,fun _ => rfl⟩
 | succ j ih =>
   rw [PublicRun.run]
   generalize (p.machine t).run x j = s at ih ⊢
   rcases s with ⟨⟨b,es⟩,r⟩
   cases b with
   | done => exact ⟨Nat.le.step ih.1,fun h => h.elim⟩
   | ask | sign =>
     simp only [PublicRun.step,Service.machine,Service.next,List.length_cons]
     exact ⟨Nat.succ_le_succ ih.1,fun _ => congrArg Nat.succ (ih.2 trivial)⟩
abbrev Gate (sz : Sizes) (D : Type) := History sz → Query → View D → Bool
def taped (gate : Gate sz D) (coins : Tape n) : Service sz D where
 grant := p.grant
 sign := p.sign
 answer es q v :=
  if h : es.length < n then
   if gate es q v then BitVec.ofFin (coins ⟨es.length,h⟩) else p.answer es q v
  else p.answer es q v
variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
 (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
 (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
def walk := ((install w a u draw (taped s g d)).machine pg).run (original (w.build a u))
end
end Uniform2754.Compiler.Tape
