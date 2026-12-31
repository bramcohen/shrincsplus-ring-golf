import Uniform2754TransportQueueSiteSearch
namespace Uniform2754.Menu.Transport.QueueSite
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
namespace Search
structure Attempt where
 chains : Chains
 stop : State → Bool
 fuel : ℕ
def Attempt.final (t : Attempt) := t.chains.run t.stop t.fuel
structure Winner extends Attempt where
 clean : chains.Clean toAttempt.final
 selected : Half × Half
 win : Event.offer selected ∈ toAttempt.final.history
def Winner.accepted (t : Winner) := t.chains.accept t.toAttempt.final
 (t.chains.run_valid t.stop t.fuel) t.clean t.selected t.win
end Search
open Search
namespace Layout
variable {K : Type} (w : Layout K)
def down : List (Fin 7) := (List.finRange 7).reverse
def expand (k : K) : Event → List (Read Half)
 | .extend b c i => w.read (.nonce k b c i) :: down.map (fun d => w.read (.q k b c d i))
 | .consume b p => w.read (.pair k b p) :: down.map (fun d => w.read (.h k b d p))
 | .offer p => [.owner (w.pos k) (w.owner k) p.1 p.2]
def issued (k : K) (s : State) := s.history.flatMap (w.expand k)
variable (t : K → Winner)
def accepted (k : K) := (t k).accepted
def batch (k : K) := w.issued k (t k).toAttempt.final
structure Stopped (w : Layout K) where
 pos : Position
 i : Fin 64
 other : ∀ k, (pos,i.val) ≠ (w.pos k,(w.owner k).val)
 attempt : Attempt
 count : ℕ
def Stopped.layout (f : Stopped w) : Layout Unit :=
 ⟨fun _ => f.pos,fun _ => f.i,fun _ _ _ _ => Subsingleton.elim _ _⟩
def Stopped.reads (f : Stopped w) :=
 ((f.layout w).issued () f.attempt.final).take f.count
variable [Fintype K]
open Finset
def script (again : List K) (loss : List (Stopped w)) :=
 ((univ.toList ++ again).flatMap (w.batch t)) ++ loss.flatMap (fun f => f.reads w)
structure Schedule (w : Layout K) (t : K → Winner) where
 again : List K
 loss : List (Stopped w)
 reads : List (Read Half)
 order : reads.Perm (w.script t again loss)
abbrev Tape := List (Read Half)
def playback : Control (Read Half) Tape where
 next := List.head?
 advance s _ _ _ := s.tail
namespace Schedule
variable {w t} (s : Schedule w t)
 (base : Base) (fallback : Field → Half → Label) (fixed : Read Half → Label)
def setup : Setup K Tape where
 base _ := base
 fallback := fallback
 fixed := fixed
 ctrl := playback
 start := s.reads
 fuel := s.reads.length
 accept _ := True
variable [DecidableEq K]
end Schedule
end Layout
end
end Uniform2754.Menu.Transport.QueueSite
