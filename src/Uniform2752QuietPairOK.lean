import Uniform2752QuietUnion
import Uniform2752QuietPair
import Uniform2752QuietBound
import Uniform2752QuietAllSlots
namespace Uniform2754.ChainDetailed.Product
open Finset Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Reentry Contacts Paths PhysicalRanks
open scoped Classical BigOperators NNRat
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8000
noncomputable section
theorem sparse_card_le (k : Fin 3) (S : Finset (Reentry.Core k))
  (hs : Reentry.Sparse (Reentry.routeOf k) (Reentry.blank : Reentry.Core k → Unit) S 4 ((2 : ℚ) ^ 40)) :
  (S.card : ℚ) ≤ 2 ^ 40 := by
 have h1 := card_le_keys (Reentry.routeOf k) Reentry.blank S 4 ((2 : ℚ) ^ 40) hs
 have hone : ((S.image (Reentry.blank : Reentry.Core k → Unit)).card : ℚ) ≤ 1 := by
  exact_mod_cast (card_le_one.mpr fun _ _ _ _ => rfl)
 have h2 : (S.card : ℚ) ≤ 1 * (2 : ℚ) ^ 40 :=
  h1.trans (mul_le_mul_of_nonneg_right hone (by positivity))
 rwa [one_mul] at h2
theorem pairOK_coupled (k : Fin 3) (z : Reentry.Core k)
  (A B : Fin 4 → Reentry.Prefix4 k → Finset (Reentry.Core k)) (m : Fin 4)
  (hC : CoupledPair4 k z 11 (A m) (B m)) :
  PairOK (Reentry.routeOf k) ((fromRoute (Reentry.coreWord k z)).site 44) A B
   (fun _ => (2 : ℚ) ^ 40) (fun _ => 39 / 40 * ((Event.width k - 1 : ℕ) : ℚ) * 2 ^ 44)
   (fun _ => 0) (fun _ => 1 / 2048) (fun _ => 0) (fun _ => 5 / 9984) m := by
 have hq := coupled_union_quiet k z (A m) (B m) hC
 have hcard : ((univ.biUnion (A m)).card : ℚ) ≤ 39 / 40 * ((Event.width k - 1 : ℕ) : ℚ) * 2 ^ 44 := by
  exact_mod_cast quietHistoryCard_eleven_proved k z _ hq
 refine ⟨coupled_disjoint k z (A m) (B m) hC, by positivity, ?_, ?_, ?_, hcard, ?_⟩
 · exact fun s => fill_nonneg _ 0 (1 / 2048) le_rfl (by norm_num) (by norm_num) s
 · exact fun p => sparse_card_le k _ (hC.2 p).2.2.1
 · exact fun p => pair_row_snd k z (A m) (B m) hC p
 · exact coupled_union_row k z (A m) (B m) hC
#print axioms sparse_card_le
#print axioms pairOK_coupled
end
end Uniform2754.ChainDetailed.Product
