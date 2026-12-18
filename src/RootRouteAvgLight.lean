import RootPrefixSingle
import RootPrefixPrice
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank.Light
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
set_option exponentiation.threshold 5000

theorem maxMult : ∀ w : Word, mult w ≤ 9 := by decide +kernel

theorem routes : Fintype.card Path = 2^50 := by
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_pi]
  simp only [L,Fintype.card_fin]
  decide +kernel

variable (i : Fin 31) (B : Fin (load i) → Path) (R : Matrix (load i))
def unitMass := scale * ((slot (layer i) : ℚ)/Zm)
def SoloAt (p : Path) (s : Fin 14) := 2 ≤ s.val ∧ ∃ n, Solo i B s p n
def isolated (p : Path) := univ.filter (SoloAt i B p)
def factorBound (p : Path) := ((9:ℚ)/255)^(isolated i B p).card

def beforeGuard (p : Path) := unitMass i * ∏ s, fraction i B p s (R s)
def owner (p : Path) := home i (pack p 0)

theorem slotLimit (p : Path) (s : Fin 14) :
    fraction i B p s (R s) ≤ if s ∈ isolated i B p then (9:ℚ)/255 else 1 := by
  split
  next h =>
    obtain ⟨hs,n,hn⟩ := (mem_filter.mp h).2
    rw [soloFraction i B s p n hs hn]
    exact div_le_div_of_nonneg_right (by exact_mod_cast maxMult (R s n)) (by norm_num)
  next =>
    exact umean_le_one_of_ind _

theorem upper (p : Path) :
    0 ≤ beforeGuard i B R p ∧ beforeGuard i B R p ≤ unitMass i * factorBound i B p := by
  have h : 0 ≤ unitMass i := by have := scale_pos; unfold unitMass; positivity
  have n (s : Fin 14) : 0 ≤ fraction i B p s (R s) :=
    umean_nonneg (fun a => by unfold passBit; split <;> norm_num)
  refine ⟨mul_nonneg h (prod_nonneg fun s _ => n s), mul_le_mul_of_nonneg_left ?_ h⟩
  apply le_trans (prod_le_prod (fun s _ => n s) (fun s _ => slotLimit i B R p s))
  rw [prod_ite]
  simp [factorBound,div_pow]

variable (a : Fin (load i) → Guard)
def chunk (p : Path) := beforeGuard i B R p * gateFraction i (affix B R) a (owner i p)

theorem chunkBound (p : Path) :
    0 ≤ chunk i B R a p ∧ chunk i B R a p ≤ unitMass i * factorBound i B p := by
  have e := upper i B R p
  have l : 0 ≤ gateFraction i (affix B R) a (owner i p) :=
    umean_nonneg (fun g => by unfold gateScore; split <;> norm_num)
  have h : gateFraction i (affix B R) a (owner i p) ≤ 1 :=
    umean_le_one_of_ind _
  exact ⟨mul_nonneg e.1 l,(mul_le_of_le_one_right e.1 h).trans e.2⟩

theorem whole : observed i B (R,a) = umean Path (chunk i B R a) := by
  rw [decompose]
  change (∑ j, fundsAt (split i) (affix B R) j a) = _
  simp_rw [factorFunds,collapse,← umean_mul_right]
  rw [←umean_sum]
  apply umean_congr
  intro p
  simp only [routeScore,coeff,ite_mul,zero_mul,sum_ite_eq,mem_univ,if_true]
  rfl
#print axioms whole
#print axioms chunkBound
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank.Light
