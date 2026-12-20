import Uniform2754IncompleteTerminalConvolution
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteRows (Roots)
open _root_.Uniform2754.IncompleteEndFold (spot lin pmul pone)
variable {R : Roots} {B a w q r : ℕ} {rho : ℕ → ℚ≥0}

def Enough (rho : ℕ → ℚ≥0) := ∀ m, 1 ≤ m → m ≤ 28 → repairPrice m ≤ rho m

def failedSlots (M : ℕ) := (List.range 4).filter fun i => M.testBit i

theorem spotMono (p : ℕ → ℚ≥0 × ℚ≥0) (cost : Enough rho) (i m d : ℕ) :
    spot repairPrice p 28 i m d ≤ spot rho p 28 i m d := by
  unfold spot
  split
  · rename_i h
    rw [lin,lin,if_pos rfl,if_pos rfl]
    exact mul_le_mul' (cost m h.1 h.2) le_rfl
  exact le_rfl

theorem repairMono (p : ℕ → ℚ≥0 × ℚ≥0) (cost : Enough rho) (b h r : ℕ) (L : List ℕ) :
    L.foldr (fun i acc => pmul (spot repairPrice p 28 (b+i+1)) acc) pone h r ≤
      L.foldr (fun i acc => pmul (spot rho p 28 (b+i+1)) acc) pone h r := by
  induction L generalizing h r with
  | nil => exact le_rfl
  | cons i L ih =>
    rw [List.foldr_cons,List.foldr_cons,pmul,pmul]
    exact sum_le_sum fun m _ => sum_le_sum fun d _ =>
      mul_le_mul' (spotMono p cost _ _ _) (ih _ _)

theorem repairLe (ok : Rates R) (ha : a ≤ 8) (hr : 0 < r → 2 ≤ q ∧ q ≤ 28)
    (lo : 36 ≤ B) (hw : B ≤ w) (stop : w+4 ≤ 44) (cost : Enough rho)
    (bs : List Bool) (M h : ℕ) :
    repairRows (rates R a q 0) B bs w (failedSlots M) h r ≤
      (_root_.Uniform2754.IncompleteEndFold.repair rho (rates R a q 0) 28 (w-B) M h r : ℚ) := by
  have lim : ∀ i ∈ failedSlots M, i < 4 :=
    fun _ hi => List.mem_range.mp (List.mem_filter.mp hi).1
  exact (rowsLe ok ha hr lo hw stop bs _ lim h).trans
    (NNRat.cast_le.mpr (repairMono _ cost _ _ _ _))

#print axioms repairLe
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
