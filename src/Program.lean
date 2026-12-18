import Pulse
import TraceExact
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

attribute [local irreducible] edge Joint.read wire lowPos lastBit

attribute [local irreducible] taps echo trace profile event pos wanted other exactEnd
attribute [local instance] records

-- The ordinary word has only six symbols. Exact terminal contacts
-- keep the last bit; nonexact ones keep their site class and last bit.
structure Script where
  startSame : Bool
  word : Fin 43 → Pulse
  endBit : Option (Fin 2)
  projection : Option (ℕ × ℕ)

def script (x : Phys) (v : Path) : Script :=
  ⟨decide (v.1.val%16=x.1.val),
   fun n => pulse (edge v n) (edge (liftPath x) n),
   if exactEnd x v then some (edge v 43).2 else none,echo x v⟩

theorem sameEdges {x : Phys} {v w : Path} (eq : script x v=script x w)
    (n : ℕ) (h : n<43) (c : touch (edge v n) (edge (liftPath x) n)) :
    edge v n=edge w n :=
  recoverPulse _ _ _ (congrArg (fun r : Script => r.word ⟨n,h⟩) eq) c

theorem preChild (v : Path) : lowPos v=child (edge v 42) := by
  rw [←(Prod.mk.inj (rawEnd v)).1,edgeChild _ _ (by decide),edge]

theorem preSibling (x : Phys) : other x=sibling (edge (liftPath x) 42) := by
  have h := (pairRead (liftPath x) (r:=13) (d:=1) (by decide) (by decide) (by omega)).2
  have e := endOffset
  rw [show 14=13+1 from rfl,nextOffset] at e
  change offset 13+3=44 at e
  rw [show offset 13+1=42 by omega] at h
  rw [other]
  exact h

theorem lastEdge {x : Phys} {v w : Path} (eq : script x v=script x w) (h : exactEnd x v) :
    edge v 43=edge w 43 := by
  have bits : (if exactEnd x v then some (edge v 43).2 else none) =
      (if exactEnd x w then some (edge w 43).2 else none) :=
    congrArg Script.endBit eq
  rw [if_pos h] at bits
  split at bits
  · apply Prod.ext _ (Option.some.inj bits)
    have c : touch (edge v 42) (edge (liftPath x) 42) := by
      rw [exactEnd,wanted,preChild,preChild,preSibling] at h
      exact .inr (h.imp_right Or.inl)
    have u := sameEdges eq 42 (by decide) c
    apply nextMatch v w 42 (by decide)
    rw [u]
  · contradiction

theorem fromScript {x : Phys} {v w : Path} (eq : script x v=script x w) :
    trace x v = trace x w := by
  have pos (n : ℕ) (m : Option Token) (v w : Path) (q : script x v=script x w)
      (a : taps x v n = m) (b : m ≠ none) : taps x w n = m := by
    rw [taps] at a ⊢
    split at a
    · rename_i H
      rcases H with ⟨h,c⟩|⟨rfl,c⟩
      · rw [sameEdges q n h c] at a c
        rw [if_pos (.inl ⟨h,c⟩)]
        exact a
      · have z := lastEdge q c
        have bits : (if exactEnd x w then some (edge w 43).2 else none) =
            (if exactEnd x v then some (edge v 43).2 else none) := congrArg Script.endBit q.symm
        have wc : exactEnd x w := by
          by_contra no
          rw [if_neg no,if_pos c] at bits
          contradiction
        rw [if_pos (.inr ⟨rfl,wc⟩),←z]
        exact a
    · exact (b a.symm).elim
  have e : taps x v = taps x w := by
    funext n
    by_cases a : taps x v n=none
    · by_cases b : taps x w n=none
      · rw [a,b]
      · exact pos n _ _ _ eq.symm rfl b
    · exact (pos n _ _ _ eq rfl a).symm
  rw [trace,trace,e]
  exact congr (congrArg (fun b => Trace.mk b (taps x w)) (congrArg Script.startSame eq))
    (congrArg Script.projection eq)

def codeRecord {x : Phys} (r : Record x) := script x (source r)
theorem injective (x : Phys) : Function.Injective (codeRecord (x:=x)) := by
  intro r s e
  exact Subtype.ext ((reproduces r).symm.trans ((fromScript e).trans (reproduces s)))
variable (i : Fin 31) (x : Phys) (last : ℕ → Curve)
def program (w : Witness i x) := fun j => codeRecord (w j)
theorem faithful : Function.Injective (program i x) := by
  intro w u e
  funext j
  exact injective x (congrFun e j)

def attainable := Set.range (program i x)
def labels : Witness i x ≃ attainable i x :=
  Equiv.ofInjective (program i x) (faithful i x)
@[instance_reducible] def population : Fintype (attainable i x) := Fintype.ofEquiv _ (labels i x)
attribute [local instance] population

theorem scriptSum :
    exactBill i x last =
    ∑ a : attainable i x, price i x last ((labels i x).symm a) *
        ∏ j, law ((labels i x).symm a j) := by
  rw [←Equiv.sum_comp (labels i x)]
  simp only [Equiv.symm_apply_apply]
  rfl
#print axioms scriptSum
#print axioms injective
end
end Short2755.Primary.Trio.Track
