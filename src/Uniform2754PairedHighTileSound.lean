import Uniform2754PairedHighTileKernel
import Uniform2754PairedHighSlices
namespace Alias29.PairLite.Tape.P2Kernel.Tile
open FastRows Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

theorem arrivalEq (u b : ℕ) (B : Rates) (f k d : ℕ) :
    arrival u b B f k d = narrow u b B f k d := by
  have r : ∀ e, sharing registered u b B false true f k 0 0 d e =
      charge registered u b B false true f k 0 0 d e :=
    fun e => sharingEq registered registered_ok u b B false true f k 0 0 d e
  rw [narrow,funext r]
  have gg (g a x y : ℕ) : gain B true g a x y = reducedGain B g := P2.reducedEq B g a x y
  rw [show charge registered u b B false true f k 0 0 d =
      slabPay registered u b k d false (decide (f=2)) (reducedGain B (if f=2 then 1 else f)) by
        funext e; rw [charge,← sharedGain,gg]]
  simp only [arrival,canonEq]
  generalize reducedGain B (if f=2 then 1 else f) = g
  generalize decide (f=2) = i
  by_cases h : capital registered u b k d false i * acc (flat g) (nr k d) < 2^stride k d
  · rw [if_pos (show capital registered u b k d false i * acc (flat g) ((k+d+1)*6) < 2^stride k d from h)]
    congr 1
    funext e
    rw [slabPay,slabCost,if_pos h]
    rfl
  · rw [if_neg (show ¬ capital registered u b k d false i * acc (flat g) ((k+d+1)*6) < 2^stride k d from h)]

variable {u b q D k : ℕ} {B C : Rates} {A : Arrivals}
theorem tailVerified (f : ℕ) (h : checkTail u b B A k f D (q+1-k-D) = true)
    (d : ℕ) (lo : D ≤ d) (hi : d ≤ q-k) (hk : k ≤ q) :
    narrow u b B f k d = A f k d := by
  have a := of_decide_eq_true
    (List.all_eq_true.mp h (d-D) (List.mem_range.mpr (by omega)))
  rw [Nat.add_sub_of_le lo,arrivalEq] at a
  exact a

theorem verified (t : ∀ f, f < 3 → checkTail u b B A k f D (q+1-k-D) = true)
    (h : checkLocal u b q D B C A k = true) (hk : k ≤ q)
    (f x y z : ℕ) (hf : f < 3) (hx : x < 9)
    (hy : y < if b ≤ 1 then 1 else 9) (hz : z < if b ≤ 2 then 1 else 9) :
    joined registered u b q D B f k x y z ≤ C false f k x y z := by
  have a := List.all_eq_true.mp h x (List.mem_range.mpr hx)
  have r := List.all_eq_true.mp a f (List.mem_range.mpr hf)
  have s := List.all_eq_true.mp r y (List.mem_range.mpr hy)
  have e := of_decide_eq_true (List.all_eq_true.mp s z (List.mem_range.mpr hz))
  have eq : (fun d => if D ≤ d ∧ d ≤ q-k then A f k d else narrow u b B f k d) =
      narrow u b B f k := by
    funext d
    split
    · rename_i p
      exact (tailVerified _ (t f hf) d p.1 p.2 hk).symm
    rfl
  simp only [cell,canonEq,memoEq,eq] at e
  simp only [joined,canonEq]
  exact e
#print axioms verified
end Alias29.PairLite.Tape.P2Kernel.Tile
