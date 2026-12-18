import Uniform2754TransportBottomDriverVacant
namespace Uniform2754.Compiler.Tape
open ShrincsGolf
open Uniform2754.Menu (Answer Label Half)
open Uniform2754.Menu.Transport
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
variable {sz : Sizes} {K A : Type} {n : ℕ} (w : Layout K) (a : K → Accepted) (u : Setup K A)
variable (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (d : Tape n) (U : Table)

def Installed : Prop :=
  ∀ i k, (plan w a u draw s pg (gate w) (vacant w a u) n).key d i = some k → U k = d i

theorem agrees (copied : Installed w a u draw s pg d U)
    (H : Hash) (consistent : Consistent H U)
    (i : Fin n) (q : Query) (k es r)
    (he : walk w a u draw s pg (gate w) d i.val = ((.ask q k,es),r))
    (fresh : cached q es = none)
    (off : ∀ o, ¬Matches w a u (original (w.build a u)) q o)
    (use : selectedRegion w q) :
    (taped s (gate w) d).answer es q (PublicRun.visible (original (w.build a u)) r) = H q := by
  obtain ⟨c,hc,vc⟩ := empty_key w a u q use off
  have idx : (plan w a u draw s pg (gate w) (vacant w a u) n).key d i = some c := by
    change atStep w a u (gate w) (vacant w a u) (walk w a u draw s pg (gate w) d i.val) = some c
    rw [he]
    simp [atStep,observation,fresh,gate,use,eligible,hc,vc]
  have len := current (install w a u draw (taped s (gate w) d)) pg (original (w.build a u)) i.val
  unfold walk at he
  rw [he] at len
  have e : es.length = i.val := len.2 trivial
  have key : addr q = c.val := by
    unfold one at hc
    split at hc
    · exact congrArg Fin.val (Option.some.inj hc)
    contradiction
  rw [consistent q c key,copied i c idx]
  simp [taped,e,i.isLt,gate,use]

#print axioms agrees
end
end Uniform2754.Compiler.Tape
