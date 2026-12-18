import Uniform2754OrdinaryHistoryProbeTreeIndex
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Tree

def parentAt (e : Boundary) (x : Site) : Site :=
  ⟨(x.val * 2^layer e + index e + 1024)%2049,by omega⟩

theorem atIndex (e : Boundary) (xs : List Bool) (b : Bool) (l : xs.length=layer e) :
    ordinal xs+b.toNat=index e ↔ ∃ c : Bool,address e c=xs++[b] := by
  constructor
  · intro h
    refine ⟨!b,sameOrdinal _ _ ?_ ?_⟩
    · simp [addressLen,l]
    rw [appendLast]
    have a := addressNum e (!b)
    cases b <;> simp at h a ⊢ <;> omega
  rintro ⟨c,h⟩
  have a := addressNum e c
  rw [h,appendLast] at a
  cases c <;> cases b <;> simp at a ⊢ <;> omega

theorem traceIff (e : Boundary) (xs : List Bool) (b : Bool) (ys : List Bool)
    (t : ℕ) (x : Site) (l : xs.length=layer e) (k : layer e ≤ 9) :
    trace (xs++b::ys) t x (t+layer e) = parentAt e x ↔
      ∃ c : Bool,address e c=xs++[b] := by
  rw [←atIndex e xs b l,Fin.ext_iff,←l,traceLast,l]
  have i := indexBound e
  have j := small xs
  rw [l] at j
  have s : 2^layer e ≤ (512:ℕ) := Nat.pow_le_pow_right (by decide) k
  have v : b.toNat ≤ 1 := by cases b <;> decide
  simp only [parentAt]
  omega
#print axioms traceIff
end Seam.Tree
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
