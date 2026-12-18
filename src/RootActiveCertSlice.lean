import RootRouteAvgRest
import RootActiveCertNumbers
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootPrice
open Shared (price)
open _root_.Short2755.Primary.Grid.Join.Measure
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 5000
open Rank Rank.Light
variable (i : Fin 31) (B : Fin (load i) → Rank.Path)
def copies (p : Rank.Path) := univ.image fun r : Fin 4 =>
  ((⟨p.1.val%16 + 16*r.val,by omega⟩ : Fin 64),p.2)
def matched := univ.biUnion fun n => copies (B n)
def clean (k : ℕ) := (matched i B).filter fun p =>
  k ≤ (isolated i B p).card ∧ Rank.occupancy i B (owner i p) = 1

theorem countClean (k : ℕ) : (clean i B k).card ≤ load i * 4 := by
  apply (card_filter_le _ _).trans
  apply card_biUnion_le.trans
  have c (n : Fin (load i)) : (copies (B n)).card ≤ 4 :=
    card_image_le.trans (by simp)
  simpa using sum_le_sum (s:=univ) (fun n _ => c n)

theorem rankLimit (p : Rank.Path) :
    ∏ s, Rank.one i B p s ≤ (1/45:ℚ)^(isolated i B p).card := by
  have nn (s : Fin 14) : 0 ≤ Rank.one i B p s :=
    umean_nonneg fun _ => umean_nonneg fun a => by unfold passBit; split <;> norm_num
  have step (s : Fin 14) : Rank.one i B p s ≤ if s ∈ isolated i B p then 1/45 else 1 := by
    split
    next h =>
      obtain ⟨hs,n,hn⟩ := (mem_filter.mp h).2
      exact (soloRates i B s p n hs hn).1.le
    next =>
      unfold Rank.one
      rw [←umean_const (Fin (load i) → Word) 1]
      exact umean_mono fun m => umean_le_one_of_ind _
  apply (prod_le_prod (fun s _ => nn s) (fun s _ => step s)).trans
  rw [prod_ite]
  simp

def per (k : ℕ) := unitMass i * ((1:ℚ)/45)^k * (2548/1020^2)
theorem cleanTerm (k : ℕ) (p : Rank.Path) (h : p ∈ clean i B k) : lin i B p ≤ per i k := by
  obtain ⟨hk,ho⟩ := (mem_filter.mp h).2
  unfold lin per Rank.G
  rw [ho,Cert.lawOne.1]
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (positive i)
  exact (rankLimit i B p).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)

def slice (k : ℕ) := load i * 4 * per i k / (2^50:ℚ)

theorem sliceBound (k : ℕ) :
    umean (Draw i) (strip i B (clean i B k)) ≤ slice i k := by
  unfold strip slice
  simp only [div_eq_mul_inv,umean_mul_right,umean_sum,linExact]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (sum_le_sum (cleanTerm i B k)).trans
  rw [sum_const,nsmul_eq_mul]
  have h : 0 ≤ unitMass i := positive i
  apply mul_le_mul_of_nonneg_right _ (by unfold per; positivity)
  exact_mod_cast countClean i B k

#print axioms sliceBound
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.ActiveCert
