import Uniform2752ReaderShortListsLog

/-! ReaderIssueBuckets2752 §§1,3. Use installed frame starts and
lengths for every address, retaining the original output budgets. -/
namespace Uniform2752.Reuse.Mask.LogRows
open Uniform2752.CountScreen (data)
set_option autoImplicit false

def physicalOffers : ℕ → ℕ
  | 0 => 1150000
  | 1 => 1100000
  | 2 => 1090041
  | _ => 1328199

def physicalChild : ℕ → ℕ
  | 0 => 12250
  | 1 => 11800
  | 2 => 9270
  | _ => 10988

theorem limits {l : ℕ} (hl : l < 4) :
    (data l).offers ≤ physicalOffers l ∧ oldChild l ≤ physicalChild l := by
  rcases l with _ | _ | _ | _ | l <;> first | omega | decide +kernel

theorem deeper : 2319 ≤ 2640 ∧ 1183 ≤ 1250 ∧ 2430 ≤ 2540 := by decide

def slot (start i : ℕ) := start + 32*i

theorem within {j ref cap : ℕ} (start : ℕ) (h : j < ref) (le : ref ≤ cap) :
    slot start j + 32 ≤ slot start cap ∧ (slot start j - start) / 32 = j := by
  unfold slot
  omega

theorem counts (j : ℕ) (b : Fin 2) :
    (2*j+b.val)/2 = j ∧ (2*j+b.val)%2 = b.val ∧
    (if b.val = 0 then (j+1,j) else (j+1,j+1)) =
      ((2*j+b.val+2)/2,(2*j+b.val+1)/2) := by
  split <;> exact ⟨by omega,by omega,Prod.ext (by dsimp; omega) (by dsimp; omega)⟩

theorem owner_regions {i j : ℕ} (h : i < j) (start : ℕ) :
    start + 8192*i + 8192 ≤ start + 8192*j := by omega

end Uniform2752.Reuse.Mask.LogRows
