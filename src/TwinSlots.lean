import FlowBins
import TwinKernel
namespace Short2755.Primary.Trio.Track.Sibling
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

open Block
variable (seven : Bool) (t : Fin 14) (u : Vec) (b : Signs)
def wordCount (p : Block.Plan) : ℕ := (univ.filter (fun w : Word => Block.test u b (symbolGrant t (p,w)))).card
def slotSum (r : Role) (H : Block.Plan → Prop) :=
  ∑ p ∈ playSet t r, if H p then (wordCount t u b p : ℚ) * (planPrice seven t p / 255) else 0

theorem sumWords (r : Role) (H : Block.Plan → Prop) :
    cdf (symbolGrant t) (fun a => if H a.1 then chargeSymbol seven t r a else 0) u b =
      slotSum seven t u b r H := by
  rw [cdf,Fintype.sum_prod_type,slotSum,playSet,sum_filter]
  apply sum_congr rfl
  intro p _
  have e := plays t r p
  rw [playSet,mem_filter] at e
  simp only [mem_univ,true_and] at e
  by_cases k : validRole t r p
  · rw [if_pos (e.mpr k)]
    by_cases m : H p
    · simp only [chargeSymbol,k,m,if_true]
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      rfl
    · simp [m]
  · rw [if_neg (mt e.mp k)]
    simp [chargeSymbol,k]

def exits (p : Block.Plan) := if t.val=13 then tipHit p true ∨ tipHit p false else outFlag t p

def slotPair (r : Role) : Rate :=
  (slotSum seven t u b r (fun p => ¬exits t p),slotSum seven t u b r (exits t))

attribute [local irreducible] cdf slotSum
theorem slotExact (r : Role) :
    rolePair seven t u b r=slotPair seven t u b r := by
  have e : symbolFlag t = fun a => exits t a.1 := rfl
  simp only [rolePair,slotPair,e]
  congr 1
  · refine Eq.trans ?_ (sumWords seven t u b r (fun p => ¬exits t p))
    congr 1
    funext a
    by_cases e : exits t a.1 <;> simp [e]
  · exact sumWords seven t u b r (exits t)


def fastCDF (q k r n : ℕ) (v : Vec) (a : Signs) :=
  if Block.test v a 0 then poly
    (List.replicate k (slotPair seven t v a .present) ++
     List.replicate r (slotPair seven t v a .start) ++
     List.replicate (q-k-r) (slotPair seven t v a .idle)) n else 0

theorem fastExact (q k r n : ℕ) : rowCDF seven t q k r n = fastCDF seven t q k r n := by
  funext v a
  simp only [rowCDF,rolePolynomial,slotExact,fastCDF]

#print axioms fastExact
end
end Short2755.Primary.Trio.Track.Sibling
