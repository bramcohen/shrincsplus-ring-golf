import PairActual
namespace Short2755.Primary.FullGuard
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

open Trio (Phys dest directNN number)
open TrioCross (amount lost)
open Shared
section
variable {A J : Type} [Fintype A] [Fintype J] [DecidableEq A] [DecidableEq J]
def lump (d : A → J) (f : A → ℚ) (j : J) := ∑ p ∈ univ.filter (fun p => d p = j), f p
omit [DecidableEq A] in
theorem collect (d : A → J) (f : A → ℚ) (g : J → ℚ) :
    ∑ p, f p * g (d p) = ∑ j, lump d f j * g j := by
  rw [←sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=d) (fun _ _ => mem_univ _)]
  apply sum_congr rfl
  intro j _
  rw [lump,sum_mul]
  exact sum_congr rfl fun p h => by rw [(mem_filter.mp h).2]

theorem collectPairs (d : A → J) (f g : A → ℚ) (k : J → J → ℚ) :
    (∑ p, ∑ q ∈ univ.erase p, f p * g q * k (d p) (d q)) =
    (∑ j, ∑ l, lump d f j * lump d g l * k j l) -
      ∑ p, f p * g p * k (d p) (d p) := by
  have h (p : A) : (∑ q, f p * g q * k (d p) (d q)) =
      f p * ∑ l, lump d g l * k (d p) l := by
    rw [←collect d g (k (d p)),mul_sum]
    simp only [mul_assoc]
  have e : (∑ p, ∑ q, f p * g q * k (d p) (d q)) =
      ∑ j, ∑ l, lump d f j * lump d g l * k j l := by
    simp_rw [h]
    rw [collect d f (fun j => ∑ l, lump d g l * k j l)]
    simp only [mul_sum,mul_assoc]
  rw [←e,←sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  exact eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ p))
end

variable (i : Fin 31) (B : Fin (load i) → Rank.Path) (R : Matrix (load i))
def groupMean (j : Fin 512) := Cert.exactMean (occupancy i B j)
def groupSecond (j : Fin 512) := tabSecond (occupancy i B j)
def sameGroup (f g : Phys → ℚ) :=
  (∑ j, lump (dest i) f j * lump (dest i) g j * groupSecond i B j) -
    ∑ p, f p * g p * groupSecond i B (dest i p)
def differentGroup (f g : Phys → ℚ) :=
  let u j := lump (dest i) f j * groupMean i B j
  let v j := lump (dest i) g j * groupMean i B j
  (∑ j, u j) * (∑ j, v j) - ∑ j, u j * v j

theorem groupAway (b : Bool) (g : Phys → ℚ) :
    away i B R b g =
    (if b then sameGroup i B (delta i B R) g else differentGroup i B (delta i B R) g) /
    (4*d .equal) := by
  let k (j l : Fin 512) := if decide (j=l)=b then GG i B j l else 0
  let f := delta i B R
  have h (p q : Phys) :
      (if decide (dest i p = dest i q) = b then f p * g q * GG i B (dest i p) (dest i q) else 0)
        = f p * g q * k (dest i p) (dest i q) := by
    unfold k
    split <;> simp
  unfold away
  change (∑ p, ∑ q ∈ univ.erase p, if decide (dest i p = dest i q) = b then
      f p * g q * GG i B (dest i p) (dest i q) else 0) / _ = _
  simp_rw [h]
  rw [collectPairs]
  congr 1
  cases b
  · simp only [Bool.false_eq_true,if_false,differentGroup]
    have e (j l : Fin 512) :
        lump (dest i) f j * lump (dest i) g l * k j l =
          lump (dest i) f j * groupMean i B j * (lump (dest i) g l * groupMean i B l) -
          (if j=l then lump (dest i) f j * groupMean i B j * (lump (dest i) g j * groupMean i B j) else 0) := by
      by_cases t : j=l
      · subst l; simp [k]
      · simp [k,t,pairLookup,groupMean];ring
    simp_rw [e]
    simp [k,sum_sub_distrib,mul_sum,sum_mul,f]
    exact sum_comm
  · simp [k,pairLookup,sameGroup,groupSecond,mul_ite,f]
#print axioms collectPairs
#print axioms groupAway
end
end Short2755.Primary.FullGuard
