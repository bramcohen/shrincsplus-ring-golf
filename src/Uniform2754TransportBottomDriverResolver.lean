import Uniform2754TransportBottomDriverAlign
namespace Uniform2754.Compiler
open ShrincsGolf
open Uniform2754.Menu (Label Answer Extra label extra)
open Uniform2754.Menu.Transport (Table original admitted)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 9000
set_option exponentiation.threshold 10000
def fill (v : Label) (e : Extra) : Answer :=
 if h : ∃ z, label z = v ∧ extra z = e then h.choose else 0
def Consistent (h : Hash) (T : Table) :=
 ∀ q : Query, ∀ k : Menu.Transport.Cell, addr q = k.val → h q = BitVec.ofFin (T k)
variable {K A : Type} (w : Layout K) (a : K → Accepted) (u : Setup K A)
 (h : Hash) (T : Table) (draw : Output K → Label → Extra)
def supplied (v : View (K × Coord)) (o : Output K) : Label :=
 if e : ∃ j, chosen a j = o then (v e.choose).getD (0,0) else saved a o
def Retained : Prop :=
 ∀ o, examined a o → middle o →
   draw o (saved a o) =
    extra (T ((w.build a u).cell (original (w.build a u)) (w.read o)))
def stored (v : View (K × Coord)) (o : Output K) : BitVec 256 :=
 let l := supplied a v o
 BitVec.ofFin (fill l (draw o l))
def available (v : View (K × Coord)) (j : K × Coord) := (v j).isSome
def resolver (v : View (K × Coord)) (q : Query) (other : BitVec 256) : BitVec 256 :=
 if e : ∃ o, w.Recognized a u (available v) v (addr q) o then
  stored a draw v e.choose
 else other
end
end Uniform2754.Compiler
