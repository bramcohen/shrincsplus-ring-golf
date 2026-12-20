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

variable (path : ℕ → Site) (hp : ∀ t, path (t+1) = step (path t) ((rows h).bits t))

include hp in
theorem relative_root_pair {t : ℕ} (lo : 2 ≤ t) (hi : t ≤ 46) (z : Site)
    (hz : z ∈ kids (fullRoots path b (t-1))) :
    cc z - cc (path t) ∈ Date.pair (2*parentCC h t-2) := by
  obtain ⟨x,hx,j,rfl⟩ := (mem_kids _ _).mp hz
  rw [fullRoots,if_pos (by omega),mem_singleton] at hx
  subst x
  rw [show cc (step (rt path b (t-1-1)) j) - cc (path t) = -2 * off path t (step (rt path b (t-1-1)) j)
    from by unfold cc off; ring]
  have hs := off_step path b hp (t-1) (rt path b (t-1-1)) j
  rw [Nat.sub_add_cancel (by omega),off_rt path b hp (by omega)] at hs
  rw [hs,Forest.kidsd,parentCC,Date.pair,mem_insert,mem_singleton]
  cases j
  · right; simp only [Bool.toNat_false,Nat.cast_zero]; ring
  · left; simp only [Bool.toNat_true,Nat.cast_one]; ring

theorem root_children_ten : (kids (fullRoots path b 9)).Nonempty := by
  exact ⟨step (rt path b 8) false, (mem_kids _ _).mpr
    ⟨rt path b 8, by simp [fullRoots], false, rfl⟩⟩

include hp in
theorem full_normalizer (xi : d.xi = 6)
    (rate : ∀ i : Fin 32, d.lam * d.w (i.val+10) = (gasU : ℝ))
    (price : ∀ i : Fin 32, d.kap (i.val+10) = (kapF i : ℝ))
    (partner : ∀ i : Fin 32, d.B (i.val+10) = 1+Forest.bb param (i.val+10))
    (orphan : ∀ i : Fin 32, d.orph (i.val+10) =
      fun z => Forest.orph param b (i.val+10) (off path (i.val+10) z))
    (root : ∀ i : Fin 32, d.rootKid (i.val+10) ⊆ kids (fullRoots path b (i.val+10-1)))
    (region : ∀ i : Fin 32, ∀ y ∈ d.region (i.val+10),
      y - cc (path (i.val+10)) ∈ window (winCC h (i.val+10)+1023) 4) :
    d.normalizer 32 9 ≤ (fullCap h : ℝ) / 100000 := by
  apply product_full h d
  intro i
  rw [Schedule.gamma,rate,xi,price,partner,orphan]
  refine gasGam_all h i (cc (path (i.val+10))) (off path (i.val+10)) _ _ ?_ ?_ (region i)
  · intro z; unfold cc off; ring
  · exact fun z hz => relative_root_pair h path hp (by omega) (by omega) z (root i hz)

#print axioms root_children_ten
#print axioms full_normalizer
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert
