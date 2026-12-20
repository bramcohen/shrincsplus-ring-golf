import Uniform2754IncompletePrefixAttach
import Uniform2754IncompletePrefixPrimary
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout
variable {ι : Type} [Fintype ι]

private theorem paidLe {P Q : Prop} (e : P → Q) : Masks.ind P ≤ Masks.ind Q := by
  by_cases hp : P
  · simp [Masks.ind,hp,e hp]
  simp only [Masks.ind,if_neg hp]
  split <;> norm_num

theorem assemble (B : ↥(catalog j k L q) → ι → Basis q)
    (pay : ↥(catalog j k L q) → ι → ℚ≥0)
    (cover : ∀ z w, runAt j k L w z → ∀ d : ↥(catalog j k L q), d.val.Fits j k L w z →
      1 ≤ ∑ i, (pay d i : ℚ) * Masks.ind ((B d i).holds z)) :
    PrimaryCover (fun x : ↥(catalog j k L q) × ι => (attach x.1 (B x.1 x.2)).stem k j L)
      (fun x => pay x.1 x.2) j k L := by
  intro z w e
  obtain ⟨a,m,ok⟩ := represented e
  let d : ↥(catalog j k L q) := ⟨a,m⟩
  rw [Fintype.sum_prod_type]
  refine (cover z w e d ok).trans (le_trans ?_ (single_le_sum (s:=univ) ?_ (mem_univ d)))
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (paidLe fun h => ⟨attached d e ok (B d i) h,ok.frame,rfl⟩) (pay d i).property
  intro x _
  refine sum_nonneg fun i _ => mul_nonneg (pay x i).property ?_
  exact (show ∀ P : Prop, 0 ≤ Masks.ind P from fun P => by unfold Masks.ind; split <;> norm_num) _

#print axioms assemble
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
