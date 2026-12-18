import Uniform2754TransportBottomDriverTarget
namespace Uniform2754.Compiler
open ShrincsGolf OracleComp OracleSpec
open _root_.Alias29.Contest
open Uniform2754.Menu (Label Extra)
open Uniform2754.Menu.Transport (Table original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 10000

variable {sz : Sizes} {K A : Type}
open Finset
open Uniform2754.Menu (label mass fiber Answer)
variable (w : Layout K) (a : K → Accepted) (u : Setup K A) (T : Table)
    (draw : Output K → Label → Extra) (q : Query) (r : K × Coord → Bool)
def protectedHit (z : Answer) : Prop := w.target a (addr q) = some (label z)

theorem raw_bound :
    (((univ : Finset Answer).filter (protectedHit w a q)).card : ℚ) / (2^256:ℚ) ≤ Menu.m := by
  cases e : w.target a (addr q) with
  | none =>
    have empty : univ.filter (protectedHit w a q) = ∅ := by
      ext i
      simp [protectedHit,e]
    rw [empty,card_empty,Nat.cast_zero,zero_div]
    exact Menu.exact_limits.1
  | some v =>
    have exactFiber : univ.filter (protectedHit w a q) = fiber v := by
      ext i
      simp [protectedHit,e,fiber,eq_comm]
    rw [exactFiber]
    exact Menu.mass_le v

theorem recognized_saved (ret : Retained w a u T draw) (hr : Forward r)
    (ht : w.FromTable a u T) (o : Output K)
    (h : w.Recognized a u r (PublicRun.visible (original (w.build a u)) r) (addr q) o) :
    label (stored a draw (PublicRun.visible (original (w.build a u)) r) o).toFin = saved a o := by
  have cl : ∀ j, chosen a j = o → r j = true := by
    intro j hj
    subst o
    exact hr j (w.clear_inputs a u r j h.2.1 h.2.2.1)
  have eq := w.saved_answer a u T ht h.1
  rw [stored,supplied_eq w a u r o cl,ret o h.1 h.2.1,←eq,answer,fill_eq]

theorem output_step (ret : Retained w a u T draw) (hr : Forward r)
    (ht : w.FromTable a u T) (z : Answer)
    (hit : let v := PublicRun.visible (original (w.build a u)) r
           protectedHit w a q (resolver w a u draw v q (BitVec.ofFin z)).toFin) :
    protectedHit w a q z ∨
      ∃ o : Output K, pin a o = o ∧
        w.Recognized a u r (PublicRun.visible (original (w.build a u)) r) (addr q) o := by
  dsimp only [resolver] at hit
  rw [available_eq] at hit
  split at hit
  · rename_i e
    right
    refine ⟨e.choose,?_,e.choose_spec⟩
    have h := (w.recognized_iff a u r _ _ _).mp e.choose_spec
    have key : w.addresses (addr q) e.choose :=
      ⟨_,_,w.read e.choose,h.2.2.2.symm,rfl⟩
    rw [protectedHit,w.target_eq a _ e.choose key,
      recognized_saved w a u T draw q r ret hr ht e.choose e.choose_spec] at hit
    exact (pin_alias a e.choose h.1 (Option.some.inj hit).symm).symm
  exact Or.inl hit

#print axioms output_step
#print axioms raw_bound
end
end Uniform2754.Compiler
