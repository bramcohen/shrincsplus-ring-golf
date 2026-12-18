import Uniform2754TransportBottomDriverPast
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

variable (w : Layout K) (a : K → Accepted) (u : Setup K A)
    (draw : Layout.Output K → Label → Menu.Extra) (s : Service sz (K × Coord))
    (pg : Raw sz Bool) (g : Gate sz (K × Coord)) (d : Tape n)
open Uniform2754.Menu.Transport (Cell)
variable (ok : Cell → Prop)
def eligible (q : Query) : Option Cell :=
  (one q).filter fun k => decide (ok k)

def atStep (state : Session sz × (K × Coord → Bool)) :=
  (observation w a u g state).bind (eligible ok)

theorem source (state : Session sz × (K × Coord → Bool)) (k : Cell)
    (he : atStep w a u g ok state = some k) :
    ∃ q cont es r, state = ((.ask q cont,es),r) ∧
      cached q es = none ∧ one q = some k ∧ ok k ∧
      g es q (PublicRun.visible (original (w.build a u)) r) = true := by
  rcases state with ⟨⟨b,es⟩,r⟩
  cases b with
  | done | sign => contradiction
  | ask q cont =>
    refine ⟨q,cont,es,r,rfl,?_⟩
    simp only [atStep,observation] at he
    split at he
    · rename_i h
      simp only [Option.bind_some,eligible] at he
      cases e : one q with
      | none => simp [e] at he
      | some j =>
        rw [e] at he
        simp only [Option.filter] at he
        split at he
        · rename_i ho
          have ej := Option.some.inj he
          subst j
          exact ⟨h.1,rfl,of_decide_eq_true ho,h.2⟩
        contradiction
    contradiction

theorem ordered (i j : Fin n) (k : Cell)
    (hi : atStep w a u g ok (walk w a u draw s pg g d i.val) = some k)
    (hj : atStep w a u g ok (walk w a u draw s pg g d j.val) = some k) :
    i.val ≥ j.val := by
  obtain ⟨q,c,es,r,e,_,eq,_⟩ := source w a u g ok _ _ hi
  obtain ⟨q',c',es',r',e',empty,eq',_⟩ := source w a u g ok _ _ hj
  have same := one_unique eq eq'
  subst q'
  by_contra! h
  have read := read_once (install w a u draw (taped s g d)) pg
    (original (w.build a u)) q _ j.val h c es r e
  change cached q (walk w a u draw s pg g d j.val).1.2 ≠ none at read
  rw [e'] at read
  exact read empty

def plan (n : ℕ) : Exchange.Schedule Cell Answer n where
  key t i := atStep w a u g ok (walk w a u draw s pg g t i.val)
  before t v i same := by
    rw [past w a u draw s pg g v t i.val same i.isLt.le]
  distinct t i j k hi hj :=
    Fin.ext (le_antisymm (ordered w a u draw s pg g t ok j i k hj hi)
      (ordered w a u draw s pg g t ok i j k hi hj))

#print axioms plan
end
end Uniform2754.Compiler.Tape
