import PulseIdle
import PulseFinite
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000

variable (seven : Bool) (t : Fin 14) (u : Vec) (b : Signs)
def wordCount (p : Plan) : ℕ := (univ.filter (fun w : Word => test u b (emit t p w))).card
def slotSum (r : Role) (H : Plan → Prop) :=
  ∑ p ∈ playSet t r, if H p then (wordCount t u b p : ℚ) * (planPrice seven t p / 255) else 0

theorem sumWords (r : Role) (H : Plan → Prop) :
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
    · simp only [chargeSymbol,k,m,if_true,symbolGrant]
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      rfl
    · simp [m]
  · rw [if_neg (mt e.mp k)]
    simp [chargeSymbol,k]

def slotPair (r : Role) : Rate :=
  (slotSum seven t u b r (fun p => ¬outFlag t p),slotSum seven t u b r (outFlag t))

attribute [local irreducible] cdf slotSum
theorem slotExact (r : Role) :
    rolePair seven t u b r=slotPair seven t u b r := by
  simp only [rolePair,slotPair,symbolFlag]
  congr 1
  · refine Eq.trans ?_ (sumWords seven t u b r (fun p => ¬outFlag t p))
    congr 1
    funext a
    by_cases e : outFlag t a.1 <;> simp [e]
  · exact sumWords seven t u b r (outFlag t)

theorem idleRate (h : test u b 0) : rolePair seven t u b .idle = (1,0) := by
  have e : playSet t .idle = {blank} := by
    ext p;rw [plays,idleValid,mem_singleton]
  have c : wordCount t u b blank=255 := by
    rw [wordCount,show univ.filter (fun w : Word => test u b (emit t blank w)) = univ from
        filter_true_of_mem (fun w _ => by rw [idleGrant];exact h)]
    rw [card_univ];exact Fintype.card_fin 255
  rw [slotExact,slotPair,slotSum,slotSum,e,sum_singleton,sum_singleton,c,idlePrice]
  norm_num [idleOutput]

def jointRows (k r n : ℕ) (v : Vec) (a : Signs) :=
  if test v a 0 then poly
    (List.replicate k (slotPair seven t v a .present) ++
     List.replicate r (slotPair seven t v a .start)) n else 0

theorem jointExact (q k r n : ℕ) : rowCDF seven t q k r n = jointRows seven t k r n := by
  funext v a
  rw [rowCDF,jointRows]
  split
  · rename_i h
    rw [rolePolynomial,idleRate _ _ _ _ h,idleSuffix,slotExact,slotExact]
  · rfl

def slotEdge (k r n d : ℕ) :=
  ∑ v ∈ rowBox t, differenceAt (jointRows seven t k r n) v * effect t d v

theorem edgeExact (q k r n d : ℕ) (m : k+r≤q) :
    (pulseKernel q seven).edge t k r n d = slotEdge seven t k r n d := by
  simp only [pulseKernel,if_pos m,atFin,tableRow,jointExact,slotEdge]

#print axioms slotExact
#print axioms edgeExact
end
end Short2755.Primary.Trio.Track.Block
