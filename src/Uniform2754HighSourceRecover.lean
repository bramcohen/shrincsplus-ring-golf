import Uniform2754HighSourceBranch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2800000
variable (t : Fin 46) (cut : ℕ) (out : Bool)
def resume (y z : Ticket) := if (!(Event.turn y t.val))=out then z else y

def replay (y z : Ticket) :=
  deal.symm (append t cut (complement t (deal y)) (deal (resume t out y z)))

theorem restored {a y z : Ticket} (e : bridge t cut out a y z) : replay t cut out y z=a := by
  have future' : holds t cut (resume t out y z) a := by
    unfold resume
    rw [e.2.1,Bool.not_not]
    have p := e.2.2
    split <;> split at p <;> first | assumption | contradiction
  apply deal.injective
  rw [replay,Equiv.apply_symm_apply]
  refine Prod.ext e.1.1 (Prod.ext ?_ (Prod.ext ?_ future'.2.2))
  · funext j
    rcases lt_trichotomy j t with h|h|h
    · simp only [append,complement,if_neg (not_lt_of_ge h.le),if_neg h.ne]
      exact e.1.2.1 j h
    · subst j
      simp only [append,complement,lt_self_iff_false,if_false,if_true]
      change (!(Event.turn y t.val))=Event.turn a t.val
      rw [e.2.1,Bool.not_not]
    · simp only [append,if_pos h]
      exact future'.1 j h
  funext j
  by_cases h : cut≤j.val
  · simp only [append,if_pos h]
    exact future'.2.1 j h
  simp only [append,complement,if_neg h]
  exact e.1.2.2 j (by omega)

variable (k : Fin 3) {n : ℕ} (x : Ticket) (i : ℕ)
    (g : List Cover.Tile) (f : Fin g.length ↪ Fin n) (p : Fin g.length)
def resumedSuffix (w : PairDraw n) :=
  beforeSuffix k x i g f w.1 ∧
    suffix k n x i (Function.update w.1 (f p) (replay t cut out (w.1 (f p)) w.2))

theorem resumePrice (tr : g ∈ Cover.triples) (ts : t.val=i+1+(g.get p).1)
    (cc : t.val/4≤cut) :
    probability (fixedRole k x i g f) ≤ probability (resumedSuffix t cut out k x i g f p) := by
  refine (shadowPrice k x i g f p t cut out tr ts cc).trans ?_
  apply probMono
  rintro w ⟨u,a,e,h⟩
  refine ⟨u,?_⟩
  rw [restored t cut out e]
  exact h
#print axioms resumePrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
