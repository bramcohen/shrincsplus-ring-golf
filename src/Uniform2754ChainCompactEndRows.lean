import Uniform2754ChainCompactMixRoute
namespace Uniform2754.ChainCompact.End
open Finset Mix Cell
set_option maxHeartbeats 900000
set_option maxRecDepth 12000
set_option exponentiation.threshold 100000
def first (n : ℕ) : ℕ → ℕ
 | 0 => 0
 | a+1 => first n a + (n+1-a)
def pos (n a b : ℕ) := first n a + b
def rawAt (n blob a b : ℕ) := fieldAt 2080 blob (pos n a b)
def row (n blob a b i : ℕ) := fieldAt 160 (rawAt n blob a b) i
def cells (n blob : ℕ) : List Outcome :=
 ((List.range (n+1)).flatMap fun a =>
   (List.range (n+1-a)).map fun b => (⟨a,b,rawAt n blob a b⟩ : Outcome)).filter
  (fun o => o.raw != 0)
theorem member (n blob : ℕ) (o : Outcome) :
  o ∈ cells n blob ↔ o.a + o.b ≤ n ∧ o.raw = rawAt n blob o.a o.b ∧ o.raw ≠ 0 := by
 cases o with
 | mk a b x =>
   simp only [cells,List.mem_filter,List.mem_flatMap,List.mem_range,List.mem_map,
    Outcome.mk.injEq,bne_iff_ne]
   constructor
   · rintro ⟨⟨c,hc,d,hd,rfl,rfl,rfl⟩,nz⟩
     exact ⟨by omega,rfl,nz⟩
   · rintro ⟨h,rfl,nz⟩
     exact ⟨⟨a,by omega,b,by omega,rfl,rfl,rfl⟩,nz⟩
end Uniform2754.ChainCompact.End
