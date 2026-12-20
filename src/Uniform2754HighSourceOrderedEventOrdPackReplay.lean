import Uniform2754HighSourceOrderedEventOrdPackValid
import Uniform2754HighSourceOrderedEventOrdPackWalkProof
import Uniform2754HighSourceOrderedEventOrdPackClasses

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Raw
variable (k : Fin 3) (b : Fin 11) (phase : Phase) (S : Res)
  (h p s labels L book : ℕ)
  (hp : Profile k b phase S (marked s) (rest h p s) (entry h))
  (hv : defects b.val h p s labels L book = 0)

include hp in
theorem value_eq (i : WordIndex b) (z : ℕ) (c : Bool) :
    value b.val h p s i.val z c =
      rates k (4*b.val) phase S z (weights b i) 4 ∅ c := by
  apply walk_eq k b phase S i _ _ _ hp
  intro d
  simp

include hp hv in
theorem replay (hl : 0 < L) (m n B : ℕ) :
    grouped (census labels L (Paths.radix b.val)) book L m n B =
      merged (key ∘ rowData k b phase S m n) m n B := by
  have hN : Paths.radix b.val < 4096 :=
    lt_of_le_of_lt (Paths.limits b.val).2 (by decide)
  rw [grouped_eq labels L _ hl hN,merged_eq]
  apply sum_congr rfl
  intro i _
  obtain ⟨hx,hy,hu,hv'⟩ := fields b.val h p s labels L book hv i
  rw [term,hx,hy,hu,hv']
  simp only [value_eq k b phase S h p s hp i,Function.comp_apply,key,rowData,data]

#print axioms replay
end Packed.Raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
