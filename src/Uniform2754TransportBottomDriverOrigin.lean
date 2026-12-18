import Uniform2754TransportBottomDriverFirst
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
variable (w : Layout K) (a : K → Accepted) (u : Setup K A) (T : Table)
    (draw : Output K → Label → Extra) (p : Service sz (K × Coord)) (t : Raw sz Bool)
    (q : Query) (v : BitVec 256)

def Marked (s : Session sz × (K × Coord → Bool)) : Prop :=
  let x := original (w.build a u)
  match s.1.1 with
  | .ask j _ => cached j s.1.2 = none ∧
      protectedHit w a j (p.answer s.1.2 j (PublicRun.visible x s.2)).toFin
  | _ => False

theorem origin (ret : Retained w a u T draw) (ht : w.FromTable a u T) (n : ℕ)
    (h : Event.read q v ∈ (((install w a u draw p).machine t).run (original (w.build a u)) n).1.2)
    (hit : protectedHit w a q v.toFin) :
    let x := original (w.build a u)
    let run := (install w a u draw p).machine t
    ∃ i : Fin n, Marked w a u p (run.run x i.val) ∨
      ∃ o : Output K, pin a o = o ∧
        w.Recognized a u (run.run x i.val).2
          (PublicRun.visible x (run.run x i.val).2) (addr q) o := by
  intro x run
  obtain ⟨i,hi,k,es,r,he,fresh,ans⟩ := first_answer (install w a u draw p) t x q v n h
  refine ⟨⟨i,hi⟩,?_⟩
  change run.run x i = ((.ask q k,es),r) at he
  have hr : Forward r := by
    have same : (run.run x i).2 = publicSet p.grant (run.run x i).1.2 :=
      released w a u draw p t x i
    rw [he] at same
    exact (show r = publicSet p.grant es from same).symm ▸ public_forward p.grant es
  change Marked w a u p (run.run x i) ∨ ∃ o, pin a o = o ∧
    w.Recognized a u (run.run x i).2 (PublicRun.visible x (run.run x i).2) (addr q) o
  rw [he]
  rw [←ans] at hit
  rcases output_step w a u T draw q r ret hr ht
      (p.answer es q (PublicRun.visible x r)).toFin hit with h|h
  · exact Or.inl ⟨fresh,h⟩
  exact Or.inr h

#print axioms origin
end
end Uniform2754.Compiler
