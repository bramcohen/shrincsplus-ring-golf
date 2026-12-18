import Uniform2754TransportBottomDriverTransfer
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

/-- Reassemble a raw response using its label and retained conditional fiber. -/
def fill (v : Label) (e : Extra) : Answer :=
  if h : ∃ z, label z = v ∧ extra z = e then h.choose else 0

theorem fill_eq (z : Answer) : fill (label z) (extra z) = z := by
  have h : ∃ y, label y = label z ∧ extra y = extra z := ⟨z,rfl,rfl⟩
  rw [fill,dif_pos h]
  exact Menu.recover h.choose_spec.1 h.choose_spec.2

def Consistent (h : Hash) (T : Table) :=
  ∀ q : Query, ∀ k : Menu.Transport.Cell, addr q = k.val → h q = BitVec.ofFin (T k)

variable {K A : Type} (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (h : Hash) (T : Table) (draw : Output K → Label → Extra)

def supplied (v : View (K × Coord)) (o : Output K) : Label :=
  if e : ∃ j, chosen a j = o then (v e.choose).getD (0,0) else saved a o

theorem supplied_eq (r : K × Coord → Bool) (o : Output K)
    (closed : ∀ j, chosen a j = o → r j = true) :
    supplied a (PublicRun.visible (original (w.build a u)) r) o = saved a o := by
  unfold supplied
  split
  · rename_i e
    rw [PublicRun.visible,if_pos (closed _ e.choose_spec)]
    exact (w.saved_chosen a u _).symm.trans (congrArg (saved a) e.choose_spec)
  · rfl

def Retained : Prop :=
  ∀ o, examined a o → middle o →
    draw o (saved a o) =
      extra (T ((w.build a u).cell (original (w.build a u)) (w.read o)))

def stored (v : View (K × Coord)) (o : Output K) : BitVec 256 :=
  let l := supplied a v o
  BitVec.ofFin (fill l (draw o l))

theorem stored_eq (consistent : Consistent h T) (ht : w.FromTable a u T)
    (fibers : Retained w a u T draw) (q : Query) (o : Output K)
    (matchAt : Matches w a u (original (w.build a u)) q o)
    (r : K × Coord → Bool) (closed : ∀ j, chosen a j = o → r j = true) :
    stored a draw (PublicRun.visible (original (w.build a u)) r) o = h q := by
  let k := (w.build a u).cell (original (w.build a u)) (w.read o)
  have eq : label (T k) = saved a o := w.saved_answer a u T ht matchAt.1
  rw [stored,supplied_eq w a u r o closed,fibers o matchAt.1 matchAt.2.1,
    ← eq,fill_eq]
  exact (consistent q k matchAt.2.2).symm


def available (v : View (K × Coord)) (j : K × Coord) := (v j).isSome

theorem available_eq (x : K × Coord → Label) (r : K × Coord → Bool) :
    available (PublicRun.visible x r) = r := by
  funext i
  cases e : r i <;> simp [available,PublicRun.visible,e]

def resolver (v : View (K × Coord)) (q : Query) (other : BitVec 256) : BitVec 256 :=
  if e : ∃ o, w.Recognized a u (available v) v (addr q) o then
    stored a draw v e.choose
  else other

theorem resolver_eq (consistent : Consistent h T) (ht : w.FromTable a u T)
    (fibers : Retained w a u T draw) (q : Query) (r : K × Coord → Bool)
    (closed : ∀ o, w.Recognized a u r (PublicRun.visible (original (w.build a u)) r) (addr q) o →
      ∀ j, chosen a j = o → r j = true)
    (clear : Clears w a u (original (w.build a u)) q r)
    (other : BitVec 256)
    (unseen : (∀ o, ¬Matches w a u (original (w.build a u)) q o) → other = h q) :
    resolver w a u draw (PublicRun.visible (original (w.build a u)) r) q other = h q := by
  rw [resolver,available_eq]
  split
  · rename_i e
    have hr := e.choose_spec
    have cl := closed _ hr
    rw [recognized_iff] at hr
    exact stored_eq w a u h T draw consistent ht fibers q _ ⟨hr.1,hr.2.1,hr.2.2.2.symm⟩ r cl
  · rename_i none
    exact unseen (fun o ho => none ⟨o,clear o ho⟩)

#print axioms resolver_eq
end
end Uniform2754.Compiler
