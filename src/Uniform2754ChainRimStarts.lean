import Uniform2754ChainRimFees
import Uniform2754ChainRimRates
import Uniform2754ChainRimPremium
import Uniform2754ChainRimLedger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Pool Pool.BatchData Assignment
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H] {D : Type} [Fintype D]
    {r : H → Choice} {b : H → Run}

open Wide.History2754.Witness.Repeated Bands

variable {g : H → Status} {u : ℕ} {j : H}


def startsAt (u : ℕ) (S : Status) (d : Fin 4) (a : ℚ) : Prop :=
  ∀ {w i k : ℕ}, 28 + d.val ≤ i → i < 36 → k ≤ 8 →
    startCost u w i k S ≤ a

theorem directStarts (hu : Width u) (h : Well 7 g) {p : H → Run}
    (hr : p ∈ Wide.available u 7 g) (mem : j ∈ Assignment.common (Choice.plain ∘ p) b)
    (d : Fin 4) : startsAt u (g j) d ((recent (poolBase d) (g j) : ℚ)/2048) :=
  fun lo hi depth => commonPoint hu h hr mem d lo hi depth

theorem sixStarts {t r : ℕ} {m : Bool} (ok : r = 1 ∨ r = 2 ∨ r = 4)
    (hu : Width u) (d : Fin 4) :
    startsAt u (.released 6 t r m) d ((units r m : ℚ)/2048) := by
  intro w i k lo hi depth
  rw [le_div_iff₀' (by norm_num : (0:ℚ) < 2048)]
  exact ageSix ok hu (by omega) hi depth

theorem startPos (u w i k : ℕ) (s : Status) : 0 ≤ startCost u w i k s := by
  cases s <;> simp only [startCost,startPin,siteRate] <;> (try split_ifs) <;> positivity

def firstMenu (d : Fin 4) (far : Bool) (credit : ℕ) (flag : Bool) :=
  ∑ k ∈ Repeated.depths far credit,
    Repeated.fee (28+d.val) k (Repeated.allowed far k credit) 1 flag

def anchor (d : Fin 4) (flag : Bool) := Repeated.fee (28+d.val) 0 {0} 1 flag

theorem initialRate {d : Fin 4} {s : Status} {a : ℚ} (h : startsAt u s d a)
    (far : Bool) (credit : ℕ) :
    Bounded (scoreRate u s d far credit none) a (firstMenu d far credit) := by
  intro flag
  simp only [scoreRate,firstMenu,Repeated.chain,mul_sum]
  have eq (k : ℕ) (O : Finset ℤ) :
      Repeated.fee (28+d.val) k O (startCost u 7 (28+d.val) k s) flag =
        startCost u 7 (28+d.val) k s * Repeated.fee (28+d.val) k O 1 flag := by
    rw [←scaleFee,mul_one]
  simp only [eq]
  refine ⟨sum_nonneg fun _ _ => mul_nonneg (startPos ..) (feeNN ..),?_⟩
  exact sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
    (h le_rfl (by omega) (mem_Icc.mp (mem_filter.mp hk).1).2) (feeNN ..)

theorem anchorRate {d : Fin 4} {s : Status} {a : ℚ} (h : startsAt u s d a) :
    Bounded (rootRate u s d none) a (anchor d) := by
  intro flag
  simp only [rootRate,Repeated.chain,anchor]
  rw [show Repeated.fee (28+d.val) 0 {0} (startCost u 7 (28+d.val) 0 s) flag =
        startCost u 7 (28+d.val) 0 s * Repeated.fee (28+d.val) 0 {0} 1 flag by
          rw [←scaleFee,mul_one]]
  exact ⟨mul_nonneg (startPos ..) (feeNN ..),mul_le_mul_of_nonneg_right
    (h le_rfl (by omega) (by decide)) (feeNN ..)⟩

theorem latePrice {d : Fin 4} {s : Status} {a : ℚ} (h : startsAt u s d a)
    (C : Finset Wide.Ticket) :
    Bounded (fun y => ∑ t ∈ C,t.rate u 8 s * lateUnit t y) a (menu C lateUnit) := by
  apply tableCap C lateUnit (fun t => t.rate u 8 s) a _ (fun _ => rfl) _ (fun _ _ => feeNN ..)
  intro t _
  exact ⟨t.nonneg ..,h (by omega) (by omega) t.small⟩

theorem earlyPrice {d : Fin 4} {s : Status} {a : ℚ} (h : startsAt u s d a)
    (C : Finset Wide.Ticket) (lo : ∀ t ∈ C,d.val ≤ t.d.val) :
    Bounded (fun y => ∑ t ∈ C,t.rate u 7 s * earlyUnit t y) a (menu C earlyUnit) := by
  apply tableCap C earlyUnit (fun t => t.rate u 7 s) a _ (fun _ => rfl) _ (fun _ _ => feeNN ..)
  intro t ht
  exact ⟨t.nonneg ..,h (by have := lo t ht;omega) (by omega) t.small⟩

#print axioms initialRate
#print axioms latePrice
#print axioms earlyPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
