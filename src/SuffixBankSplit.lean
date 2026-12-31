import SuffixBankData
import VerificationUnrank
namespace Alias29.U2752.SuffixBank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen (layer newV newNX)
open Uniform2752.Rank (words)
open Uniform2752.Rank.WordScan (W Wide build lookup runAt runSplit choose selected)
open Uniform2753.CountScreen (Digits)
set_option autoImplicit false
private theorem splitAt {m n k : Nat} (eq : m+n = k) (w : Digits k) (v : W) (z : Wide) :
  let w' : Digits (m+n) := fun i => w (Fin.cast eq i)
  List.ofFn (runAt eq w v z) = List.ofFn (runSplit w' v z) ∧
   (words w' v.toNat).card = (words w v.toNat).card := by
 subst k
 exact ⟨rfl, rfl⟩
def target (l : Fin 4) := BitVec.ofNat 64 (newV l.val)
theorem target_eq (l : Fin 4) : (target l).toNat = newV l.val := by
 have := (shape l).1
 exact bv_ofNat_toNat_of_lt (by omega)
theorem decoder (l : Fin 4) (z : BitVec 112) :
  List.ofFn (Unrank.decode l (RankTests.scaled VerifyPlan.candidate l) z) =
   List.ofFn (runSplit (widths l) (target l) (z.setWidth 128)) ∧
  (words (widths l) (target l).toNat).card = newNX l.val := by
 have v : RankTests.scaled VerifyPlan.candidate l >>> 3 = target l := by
  apply BitVec.eq_of_toNat_eq
  rw [(Unrank.target l).1, target_eq]
 obtain ⟨digits, size⟩ := splitAt
  (show first l + second l = (layer l.val).plain + 9 by unfold first second; omega)
  (layer l.val).widths (target l) (z.setWidth 128)
 rw [Unrank.decode, Unrank.widths_eq, v]
 refine ⟨digits, size.trans ?_⟩
 rw [target_eq]
 exact (Uniform2752.CountScreen.counts l.isLt).1
#print axioms target_eq
#print axioms decoder
end Alias29.U2752.SuffixBank
