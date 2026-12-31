import Uniform2752NonceBuilderSchedule

/-! The actual reference list through one leaf. See ReaderBuilderWalk2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
open ShrincsGolf OracleComp
open Uniform2752.Reader.Program (queryList queryList_bind queryList_cons)
open Uniform2752.Reader.PlaceLayers
open _root_.Alias29.Images.FieldTree (Node chainNodeOf coefsM)
open _root_.Alias29.Images.Tree (seed128 htN)
open _root_.Alias29.U2754.Images (RawTable)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

def Listed {α : Type} (x : Hash) (f : OracleComp HashSpec α) : Prop :=
  ∀ q ∈ queryList x f, q ∈ queryList x (allTrees 0)

variable {x : Hash} {l t f : ℕ}

theorem Listed.parts {α β : Type} {p : OracleComp HashSpec α} {k : α → OracleComp HashSpec β}
    (a : Listed x (p >>= k)) : Listed x p ∧ Listed x (k (evalWithAnswerFn x p)) := by
  unfold Listed at a
  rw [queryList_bind] at a
  exact ⟨fun q h => a q (List.mem_append.mpr (.inl h)),
    fun q h => a q (List.mem_append.mpr (.inr h))⟩

theorem treesListed (x : Hash) (hl : l < 4) : Listed x (treeSeq 0 l (treesL l) 0) := by
  have a : Listed x (allTrees 0) := fun _ h => h
  unfold allTrees at a
  obtain ⟨h3,u⟩ := a.parts
  obtain ⟨h2,v⟩ := u.parts
  obtain ⟨h1,h0⟩ := v.parts
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem Listed.tree {n i : ℕ} (a : Listed x (treeSeq 0 l n i))
    (lo : i ≤ t) (hi : t < i+n) : Listed x (layerLeaves 0 l t) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [treeSeq] at a
    obtain ⟨head,tail⟩ := a.parts
    by_cases e : i = t
    · subst i
      exact head
    · exact ih (i := i+1) tail (by omega) (by omega)

def refCo (x : Hash) (l t f : ℕ) :=
  evalWithAnswerFn x (coefsM (seed128 0) l t (f/12))

theorem Listed.walk {n i : ℕ} {co : List ℕ} (a : Listed x (walkL 0 l t n i co))
    (lo : i ≤ f) (hi : f < i+n) (prev : i%12 ≠ 0 → co = refCo x l t i) :
    Listed x (leafL l t f (refCo x l t f)) := by
  induction n generalizing i co with
  | zero => omega
  | succ n ih =>
    have fresh : evalWithAnswerFn x (refreshL 0 l t i co) = refCo x l t i := by
      unfold refreshL
      split
      · rfl
      · rw [evalWithAnswerFn_pure]
        exact prev (by assumption)
    rw [walkL] at a
    have rest := a.parts.2
    try dsimp only at rest
    rw [fresh] at rest
    obtain ⟨head,tail⟩ := rest.parts
    by_cases e : i = f
    · subst i
      exact head
    · refine ih (i := i+1) (co := refCo x l t i) tail.parts.1 (by omega) (by omega) ?_
      intro off
      unfold refCo
      rw [show (i+1)/12 = i/12 by omega]

theorem leafListed (x : Hash) {l t f : ℕ} (hl : l < 4)
    (ht : t < treesL l) (hf : f < htN l) :
    Listed x (leafL l t f (refCo x l t f)) := by
  have a := (treesListed x hl).tree (Nat.zero_le t) (by omega)
  unfold layerLeaves at a
  exact a.walk (Nat.zero_le f) (by omega) (by simp)

theorem Listed.turn {r : RawTable} {H h : Hash} {c st n : ℕ} {es : List Node} {X : Node}
    (a : Listed (mixed r H) (chainL l t f c es st (n+1) X))
    (sched : Scheduled r H h) (hl : l < 4) (ht : t < treesL l)
    (hf : f < htN l) (hc : c < chainsL l) (hs : st+1 < widthL l c) :
    let q := stepL l t f c st es X
    h q = mixed r H q ∧
      Listed (mixed r H) (chainL l t f c es (st+1) n (chainNodeOf (mixed r H q))) := by
  intro q
  rw [chainL] at a
  obtain ⟨first,rest⟩ := a.parts
  have tag := cls_step l t f c st es X hl ht hf hc hs
  have mem : q ∈ queryList (mixed r H) (allTrees 0) :=
    first q (by change q ∈ [q]; simp)
  refine ⟨?_,rest.parts.1⟩
  have ok := sched q mem _ tag
  change cls q = _ at tag
  rw [ok,mixed,Uniform2752.Reader.PM.UpperWalk.mix,tag]
  rfl

#print axioms Listed.parts
#print axioms treesListed
#print axioms Listed.tree
#print axioms Listed.walk
#print axioms leafListed
#print axioms Listed.turn
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.TopReplay
