import Uniform2754OrdinaryHistoryProbePoolRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open _root_.Alias29.Alphabet
def digitsLast (i : ℕ) : RimArithmetic.Word :=
  [digit (word last i) 0,digit (word last i) 1,digit (word last i) 2,digit (word last i) 3]

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
set_option exponentiation.threshold 50000 in
theorem packedLast :
    (List.range 2025).map digitsLast =
    RimArithmetic.words.flatMap (fun z => List.replicate z.2 z.1) := by
  decide +kernel

theorem uniformLast (f : RimArithmetic.Word → ℚ) :
    (∑ i : Fin 2025, f (digitsLast i.val)) / 2025 = avg f := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (digitsLast i)),←List.toFinset_range,
    List.sum_toFinset _ List.nodup_range,←Function.comp_def (f := f) (g := digitsLast),
    ←List.map_map,packedLast,avg]
  suffices ∀ L : List (RimArithmetic.Word × ℕ),
      ((L.flatMap (fun z => List.replicate z.2 z.1)).map f).sum =
      (L.map fun z => (z.2:ℚ) * f z.1).sum by rw [this]
  intro L
  induction L with
  | nil => rfl
  | cons z L ih => simp only [List.flatMap_cons,List.map_append,List.sum_append,
      List.map_replicate,List.sum_replicate,nsmul_eq_mul,List.map_cons,List.sum_cons,ih]

#print axioms uniformLast
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
