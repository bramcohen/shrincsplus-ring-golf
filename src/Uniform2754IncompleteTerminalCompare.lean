import Uniform2754IncompleteTerminalAlphabet
import Uniform2754OrdinaryHistoryRanks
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
open _root_.Uniform2754.IncompleteLaw (Spec cmpMask cmpMask_lt)
variable {S : Spec} {a : ℕ} {H : Type} [Fintype H] [DecidableEq H]

def compareAt (x : Tuple4) (a : ℕ) (y : ℕ) : Fin 16 :=
  ⟨cmpMask x (unpack a y),cmpMask_lt _ _⟩

theorem pickMasks (x : Tuple4) (a : ℕ) (y : H → ℕ) (F : (H → Fin 16) → ℚ) :
    F (fun i => compareAt x a (y i)) =
      ∑ m : H → Fin 16, (∏ i, Masks.ind (cmpMask x (unpack a (y i)) = (m i).val)) * F m := by
  rw [sum_eq_single (fun i => compareAt x a (y i))]
  · simp [compareAt,Masks.ind]
  · intro m _ ne
    obtain ⟨i,h⟩ := Function.ne_iff.mp ne
    have u : cmpMask x (unpack a (y i)) ≠ (m i).val := fun e => h (Fin.ext e.symm)
    rw [prod_eq_zero (mem_univ i) (show Masks.ind _ = 0 from if_neg u),zero_mul]
  · simp

theorem Matches.helpers (ok : Matches S a) (j : ℕ) (F : (H → Fin 16) → ℚ) :
    avg (fun y : H → Fin S.r => F (fun i => compareAt (S.word j) a (y i).val)) =
      ∑ m : H → Fin 16, (∏ i, (S.comp j (m i).val : ℚ)) * F m := by
  have eq (y : H → Fin S.r) := pickMasks (S.word j) a (fun i => (y i).val) F
  rw [funext eq,avgSeries]
  apply sum_congr rfl
  intro m _
  rw [Paired.avgRight,Partial.Flex.Wide.History2754.productAvg
    (fun i (z : Fin S.r) => Masks.ind (cmpMask (S.word j) (unpack a z.val) = (m i).val))]
  simp_rw [ok.mask]

theorem Matches.column (ok : Matches S a) (F : (H → Fin 16) → ℚ) :
    avg (fun x : Fin S.r => avg (fun y : H → Fin S.r =>
      F (fun i => compareAt (unpack a x.val) a (y i).val))) =
      ∑ j ∈ range S.count, (S.fee j : ℚ) *
        ∑ m : H → Fin 16, (∏ i, (S.comp j (m i).val : ℚ)) * F m := by
  rw [ok.mean (fun w => avg (fun y : H → Fin S.r =>
    F (fun i => compareAt w a (y i).val)))]
  simp_rw [ok.helpers]

#print axioms Matches.column
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
