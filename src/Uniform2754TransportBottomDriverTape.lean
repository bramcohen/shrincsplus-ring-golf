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

theorem prefix_eq (i : Fin n) (z : Answer) (j : ℕ) (h : j ≤ i.val) :
    walk w a u draw s pg g (Function.update d i z) j = walk w a u draw s pg g d j := by
  induction j with
  | zero => simp only [walk,PublicRun.run,Service.machine]
  | succ j ih =>
    let x := original (w.build a u)
    let b := install w a u draw (taped s g (Function.update d i z))
    let c := install w a u draw (taped s g d)
    have he : (b.machine pg).run x j = (c.machine pg).run x j := ih (by omega)
    change (b.machine pg).run x (j+1) = (c.machine pg).run x (j+1)
    rw [PublicRun.run,PublicRun.run,he]
    have bound : ((c.machine pg).run x j).1.2.length ≤ j := (current c pg x j).1
    generalize (c.machine pg).run x j = state at bound ⊢
    rcases state with ⟨⟨r,es⟩,v⟩
    change es.length ≤ j at bound
    have same : (b.machine pg).merge ((r,es),v) = (c.machine pg).merge ((r,es),v) := by
      funext l
      cases r <;> simp [PublicRun.merge,Service.machine,Service.offer,b,c,install,taped]
    unfold PublicRun.step
    rw [same]
    have hj : es.length < n := by omega
    have ne : (⟨es.length,hj⟩ : Fin n) ≠ i := by intro e; have := congrArg Fin.val e; simp at this;omega
    cases r <;> simp only [Service.machine,Service.next,b,c,install,taped,dif_pos hj,
      Function.update_of_ne ne]

#print axioms prefix_eq
end
end Uniform2754.Compiler.Tape

