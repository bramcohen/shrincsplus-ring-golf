import SignLogCapChildRowModel2752

/-! See docs/reduction/SignLogCapChildTipSelectors2752.md. -/
noncomputable section
namespace Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.PairOrder
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Uniform2752.GiveUp.LogRows.Orders renaming Label → RowLabel
open ShrincsGolfCandidate.Match (disc newp)
open Alias29.Shortage (Ans)

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

variable {V : Type} {i j m n d : Nat}

def pairs : Nat → List (Nat × Nat)
  | 0 => []
  | d+1 => (pairs d ++ (List.range d).map (fun j => (d,j))) ++
      (List.range (d+1)).map (fun i => (i,d))

theorem size (m : Nat) : (pairs m).length = m*m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [pairs,List.length_append,List.length_map,List.length_range,ih]
    ring

theorem bounds (mem : (i,j) ∈ pairs m) : i < m ∧ j < m := by
  induction m with
  | zero => simp [pairs] at mem
  | succ m ih =>
    simp only [pairs,List.mem_append,List.mem_map,List.mem_range,Prod.mk.injEq] at mem
    rcases mem with (old|⟨v,hv,a,b⟩)|⟨v,hv,a,b⟩
    · have := ih old
      omega
    · omega
    · omega

theorem pairExtension (le : d ≤ m) : ∃ tail, pairs m = pairs d ++ tail := by
  induction le with
  | refl => exact ⟨[],by rw [List.append_nil]⟩
  | step le ih =>
    obtain ⟨tail,eq⟩ := ih
    rw [pairs,eq,List.append_assoc,List.append_assoc]
    exact ⟨_,rfl⟩

def atPair (n : Nat) := (pairs 25).getD n (0,0)

theorem readPair (le : m ≤ 25) (hn : n < (pairs m).length) :
    (pairs m)[n] = atPair n := by
  obtain ⟨tail,eq⟩ := pairExtension le
  rw [atPair,eq,List.getD_eq_getElem?_getD,List.getElem?_append_left hn,List.getElem?_eq_getElem hn]
  rfl

theorem livePair (le : m ≤ 25) (hn : n < m*m) :
    (atPair n).1 < m ∧ (atPair n).2 < m := by
  have hi : n < (pairs m).length := by rw [size]; exact hn
  rw [← readPair le hi]
  exact bounds (by simpa using List.getElem_mem hi)

end Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.PairOrder
end
