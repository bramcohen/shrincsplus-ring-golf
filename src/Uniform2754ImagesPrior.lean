import Uniform2754ImagesRing
namespace Alias29.U2754.Images.Bank
open ShrincsGolf Uniform2754.Calls
open Alias29.Shortage Alias29.Shortage.Keys
open Alias29.U2754.Digest (Place)
open Alias29.Images.Ring
open Alias29.Images.FieldTree (Node)
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 10000
set_option synthInstance.maxSize 35000
attribute [local irreducible] book
set_option exponentiation.threshold 600

def initialData (c : Context) := prior (context (c,fun _ => 0))

theorem preRead (c : Context) (i : ↥book) (ok : publicInput i.val ∧ qLow i.val ≠ 3) :
    initialData c i = c i := by
  unfold initialData prior context
  rw [if_neg ok.2,if_pos ok.1]

theorem batch_input (c : Context) (p : Batch) (i n : ℕ) (hn : n ≤ 35) (hl : 2 ≤ p.layer)
    (tag : p.hdr.toNat % 256 = 231) (x y : Alias29.Images.FieldTree.Node) :
    let q : ↥book := ⟨ringQ p.hdr ((p.spec i).serial n) x y,included rfl⟩
    initialData c q = c q :=
  preRead c _ (batch_row p i n hn hl tag x y)

theorem ht_input (c : Context) :
    Family.Ht.Agree (Final.table (initialData c)) (Final.table c) := by
  intro q h
  unfold Final.table Alias29.Contest.extend
  split
  next hd =>
    apply preRead c ⟨q,hd⟩
    refine ⟨leaf_input h,?_⟩
    simp only [Family.Ht.available,List.mem_cons,List.not_mem_nil,or_false] at h
    change qLow q ≠ 3
    omega
  rfl

theorem actualCarry {A : Type} {l : ℕ} (g : Family.Layout A l) (seed : BitVec 128)
    (a : A) (c : Context) :
    Family.carry g seed a (initialData c) = Family.carry g seed a c :=
  congrArg BitVec.toNat (Family.Ht.stable _ _ (ht_input c) _ _)

theorem actualGates (seed : BitVec 128) (s : Place) (c : Context) :
    bottom seed s (initialData c) = bottom seed s c ∧
    program seed s (initialData c) = program seed s c := by
  unfold bottom program
  rw [actualCarry,actualCarry,actualCarry,actualCarry]
  exact ⟨rfl,rfl⟩
#print axioms actualGates
#print axioms batch_input
end
end Alias29.U2754.Images.Bank
