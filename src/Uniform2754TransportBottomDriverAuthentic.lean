import Uniform2754TransportBottomDriverReturn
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
variable {K A : Type} {sz : Sizes} {n : ℕ} (w : Layout K) (a : K → Accepted)
    (u : Setup K A) (T : Table) (p : Service sz (K × Coord)) (t : Raw sz Bool) (d : Tape n)
    (q : Query) (v : BitVec 256)

def Produced : Prop :=
  let x := original (w.build a u)
  let draw := physicalDraw w a u T
  ∃ i : Fin n, ∃ o : Layout.Output K, pin a o = o ∧
    let r := (walk w a u draw p t (gate w) d i.val).2
    w.Recognized a u r (PublicRun.visible x r) (addr q) o

theorem authentic (ht : w.FromTable a u T)
    (ev : Event.read q v ∈ (walk w a u (physicalDraw w a u T) p t (gate w) d n).1.2)
    (region : selectedRegion w q) (hit : protectedHit w a q v.toFin) :
    Produced w a u T p t d q ∨ survival w a u (physicalDraw w a u T) p t (gate w) d n = 0 := by
  let x := original (w.build a u)
  let draw := physicalDraw w a u T
  let service := install w a u draw (taped p (gate w) d)
  obtain ⟨i,hi,k,es,r,he,fresh,ans⟩ := first_answer service t x q v n ev
  have hr : Forward r := by
    have same := released w a u draw (taped p (gate w) d) t x i
    change (walk w a u draw p t (gate w) d i).2 =
      publicSet (taped p (gate w) d).grant (walk w a u draw p t (gate w) d i).1.2 at same
    change walk w a u draw p t (gate w) d i = ((.ask q k,es),r) at he
    rw [he] at same
    exact (show r = publicSet p.grant es from same).symm ▸ public_forward p.grant es
  rw [←ans] at hit
  have ret : Retained w a u T draw := fun _ _ _ => rfl
  rcases output_step w a u T draw q r ret hr ht
      ((taped p (gate w) d).answer es q (PublicRun.visible x r)).toFin hit with paid|known
  · right
    have lc := current service t x i
    rw [he] at lc
    have len : es.length = i := lc.2 trivial
    have charge : strike w a u draw p t (gate w) d ⟨i,hi⟩ := by
      refine ⟨q,?_,?_⟩
      · change observation w a u (gate w) ((service.machine t).run x i) = some q
        rw [he]
        simp [observation,fresh,gate,region]
      simpa [taped,len,gate,hi,region] using paid
    unfold survival flag
    exact if_neg (fun h => h ⟨i,hi⟩ hi charge)
  left
  obtain ⟨o,hpin,hrec⟩ := known
  refine ⟨⟨i,hi⟩,o,hpin,?_⟩
  change w.Recognized a u ((service.machine t).run x i).2
    (PublicRun.visible x ((service.machine t).run x i).2) (addr q) o
  rw [he]
  exact hrec

#print axioms authentic
end
end Uniform2754.Compiler.Tape
