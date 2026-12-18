import Uniform2754OrdinaryHistoryProbeSignedCap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

def Ready (k : ℕ) : List (X → ℚ) → Prop
  | [] => True
  | p::L => Good hit d (L.length+k) p ∧ Ready k L

theorem Ready.lower {m n : ℕ} (l : n ≤ m) {L : List (X → ℚ)}
    (g : Ready hit d m L) : Ready hit d n L := by
  induction L with
  | nil => trivial
  | cons p L ih => exact ⟨g.1.weaken hit d (by omega),ih g.2⟩

theorem Ready.cutAll {L : List (X → ℚ)} (g : Ready hit d 1 L) (q : B) :
    Ready hit d 0 (L.map (cut hit q)) := by
  induction L with
  | nil => trivial
  | cons p L ih =>
    simp only [List.map_cons,Ready,List.length_map,Nat.add_zero]
    exact ⟨g.1.restrict hit d q,ih g.2⟩

theorem Ready.before (L : List (X → ℚ)) (p : X → ℚ) (K : List (X → ℚ))
    (g : Ready hit d 0 (L ++ p::K)) (q : B) :
    Ready hit d 0 (L.map (cut hit q) ++ K) := by
  induction L with
  | nil => exact g.2
  | cons a L ih =>
    simp only [List.cons_append,Ready,List.length_append,List.length_cons,Nat.add_zero] at g
    simp only [List.map_cons,List.cons_append,Ready,List.length_append,List.length_map,Nat.add_zero]
    exact ⟨(g.1.weaken hit d (by omega : L.length+K.length+1 ≤ _)).restrict hit d q,ih g.2⟩

theorem Ready.atMiddle (L : List (X → ℚ)) (p : X → ℚ) (K : List (X → ℚ))
    (g : Ready hit d 0 (L ++ p::K)) : ∀ x,x ≠ d → 0 ≤ p x := by
  induction L with
  | nil => exact g.1.1
  | cons a L ih => exact ih g.2

theorem Ready.total (L : List (X → ℚ)) (g : Ready hit d 0 L) :
    0 ≤ eval hit L ∅ := by
  rw [emptyRate]
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons,List.prod_cons]
    have e := g.1.2 ∅ (by simp)
    exact mul_nonneg (by simpa using e) (ih g.2)

#print axioms Ready.before
end Signed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
