import Uniform2754HighSourceOrderedEventOrdForestGammaSites
import Uniform2754HighSourceOrderedEventOrdForestProduct

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
noncomputable section
set_option maxHeartbeats 1200000

open RunChain Finset ForestMass
variable (h : Bool) (d : Schedule)

theorem gamma_empty (t : ℕ) (ho : ∀ z, d.orph t z = 0) (hk : d.rootKid t = ∅) :
    d.gamma t = 1 := by
  unfold Schedule.gamma gasGam gasZ
  rw [sum_eq_single_of_mem ∅ (mem_univ _)]
  · rw [nxtRS_empty]
    exact gasWt_empty _ _ _ _
  intro S _ hS
  cases nxtRS S with
  | none => rfl
  | some l =>
    obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr hS
    simp only [gasWt]
    rw [prod_eq_zero hz (by simp [siteAct,ho,hk,kids]),mul_zero,zero_mul]

local notation "b" => Rows.bits (rows h)

structure Arrival (i : Fin 31) where
  shift : Coord
  offset : Site → Coord
  coord : ∀ z, cc z - shift = -2*offset z
  root : ∀ z ∈ d.rootKid (i.val+11), cc z - shift ∈ Date.pair (2*parentCC h (i.val+11)-2)
  region : ∀ y ∈ d.region (i.val+11), y - shift ∈ window (winCC h (i.val+11)+1023) 4
  rate : d.lam * d.w (i.val+11) = (gasU : ℝ)
  price : d.kap (i.val+11) = (kapF i.succ : ℝ)
  partner : d.B (i.val+11) = 1+Forest.bb param (i.val+11)
  orphan : d.orph (i.val+11) = fun z => Forest.orph param b (i.val+11) (offset z)

theorem normalizer_bound (first : d.gamma 10 ≤ 1) (xi : d.xi = 6)
    (arrive : ∀ i, Arrival h d i) :
    d.normalizer 32 9 ≤ (gammaCap h : ℝ) / 100000 := by
  apply normalizer_le h d first
  intro i
  let p := arrive i
  rw [Schedule.gamma,p.rate,xi,p.price,p.partner,p.orphan]
  exact gasGam_bound h i p.shift p.offset _ _ p.coord p.root p.region

#print axioms gamma_empty
#print axioms normalizer_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
