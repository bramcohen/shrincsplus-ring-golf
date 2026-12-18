import PlanAlias
import PlanPoint
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
attribute [local irreducible] edge lowPos lastBit

def rateProd (t : Fin 14) (p : Plan) (u : ℚ) :=
  ∏ d ∈ range (width 16 t), if foreignHit (atD p d) then u else 1

theorem rateBound (t : Fin 14) (p : Plan) (u : ℚ) (hu : 0≤u) (u1 : u≤1)
    (hit : Prop) (hh : hit → aliasAt p.2 ∨
      ∃ d∈range (width 16 t), foreignHit (atD p d)) :
    rateProd t p u * (if aliasAt p.2 then u else 1) ≤ (if hit then u else 1) := by
  have e : rateProd t p u ≤ 1 := by
    apply prod_le_one
    · intro d _;split <;> first | exact hu | exact zero_le_one
    · intro d _;split <;> first | exact u1 | exact le_rfl
  by_cases a : aliasAt p.2
  · rw [if_pos a]
    refine (mul_le_of_le_one_left hu e).trans ?_
    split <;> first | exact u1 | exact le_rfl
  rw [if_neg a,mul_one]
  split
  · rename_i h
    obtain ⟨d,k,l⟩ := (hh h).resolve_left a
    have b : rateProd t p u ≤ ∏ j ∈ range (width 16 t), if j=d then u else 1 := by
      apply prod_le_prod
      · intro j _;split <;> first | exact hu | exact zero_le_one
      · intro j _
        by_cases y : j=d
        · rw [y,if_pos l,if_pos rfl]
        rw [if_neg y]
        split <;> first | exact u1 | exact le_rfl
    rwa [prod_ite_eq',if_pos k] at b
  · exact e

variable {q : ℕ} (x : Phys) (B : Fin q → Path) (j : Fin q) (seven : Bool) (t : Fin 14)
theorem tipLimit (h : ordinaryTarget x seven) :
    (if t.val=13 then finalFactor x (B j) seven else 1) ≤
      (if aliasAt (plan x (B j) t).2 then unitRate x B seven t j else 1) *
        tipPrice seven (plan x (B j) t).2 := by
  unfold tipPrice
  by_cases s : t.val=13
  · have b : t=13 := Fin.ext s
    subst t
    simp only [plan,show (13:Fin 14).val=13 from rfl,if_true,exactCode,aliasCode,finalFactor]
    by_cases a : echo x (B j)=none
    · simp [a]
    have ne : ¬exactEnd x (B j) := fun e => a (by rw [echo,if_pos e])
    rw [if_neg ne,if_neg a,if_pos a,if_pos a,if_neg ne]
    have r := aliasLimit x B j seven h a
    have m := mul_le_mul_of_nonneg_left r (by unfold aliases;split <;> norm_num : 0 ≤ aliases seven)
    linarith
  · simp [plan,s,hasBit,aliasAt]

theorem sawTrigger (h : triggered x (B j) t) :
    aliasAt (plan x (B j) t).2 ∨
      ∃ d∈range (width 16 t), foreignHit (atD (plan x (B j) t) d) := by
  rw [physicalAlias]
  rcases h.1 with m|a
  · obtain ⟨n,r,f⟩ := firstForeign x (B j) t t.isLt m h.2
    have e := Nat.add_sub_of_le r.1
    have l := (localRange t (n-offset t)).mp (by rwa [e])
    have k := r.2.1
    rw [nextOffset] at k
    exact Or.inr ⟨_,mem_range.mpr (show n-offset t<width 16 t by omega),
      by rw [localPulse _ _ _ _ l,e,atForeign];exact f⟩
  · exact Or.inl a

theorem planLimit (h : ordinaryTarget x seven) :
    chunkPrice x (B j) seven t ≤
      (if triggered x (B j) t then unitRate x B seven t j else 1) *
        planPrice seven t (plan x (B j) t) := by
  let u := unitRate x B seven t j
  let p := plan x (B j) t
  have u0 : 0≤u := (oldAge t).1.trans (oldRate x B j seven t).1
  have v : chunk x (B j) t ≤ rateProd t p u * rowPrice t p := by
    rw [rateProd,rowPrice,←prod_mul_distrib]
    exact prod_le_prod (fun _ _ => edgeNN _ _ _) (fun d a => pointLimit x t B j seven d (mem_range.mp a))
  have z : 0 ≤ (if aliasAt p.2 then u else 1) * tipPrice seven p.2 :=
    mul_nonneg (by split <;> first | exact u0 | exact zero_le_one) (tipNN _ _)
  have r := rateBound t p u u0 (oldRate x B j seven t).2 (triggered x (B j) t) (sawTrigger x B j t)
  rw [chunkPrice]
  refine (mul_le_mul_of_nonneg_left (tipLimit x B j seven t h)
      (show 0 ≤ chunk x (B j) t from prod_nonneg fun _ _ => edgeNN _ _ _)).trans ?_
  refine (mul_le_mul_of_nonneg_right v z).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right r (planNN seven t p))
  unfold planPrice
  exact le_of_eq (by ring)

#print axioms planLimit
end
end Short2755.Primary.Trio.Track.Block
