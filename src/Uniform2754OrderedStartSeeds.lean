import Uniform2754OrderedStartOffset
import Uniform2754OrderedStartExposure
import Uniform2754CompleteEnlarge
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 35000
set_option Elab.async false

namespace Forest.Physical.Start
open Coins Coins.Account Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths Coins.Account.CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open HighSource.Return.OrbitBill

open _root_.Short2755.Primary.RootGame.Alias29 (Site)


namespace Seeds

variable {k : Fin 3} {d s : ℕ} {P : Ticket → Prop} {T : Finset Seed}

/-- A row with fixed target site at the initial child. -/
def represented (k : Fin 3) (B s : ℕ) (y : Site) (P : Ticket → Prop) (r : Seed) :=
  ∃ x, P x ∧ turnTape x = r.2 ∧
    (play r).site s = AnyCut.normal y B s ((Event.path k x).site s)

/-- Holding the cut key fixed, the earlier seed bits together with
arbitrary later directions inject into the owner's site fiber. -/
theorem inject (hi : s ≤ 46) (h : Exposed k s P) (z : Density.Key s) (a : Site)
    (rep : ∀ r ∈ Density.fiber T z, ∃ x, P x ∧ turnTape x = r.2 ∧
      (Event.path k x).site s = a) :
    (Density.fiber T z).card * 2^(46-s) ≤
      ((_root_.Uniform2754.OrderedStart.Pivot.pool P).filter fun x => (Event.path k x).site s = a).card := by
  choose! ticket spec using rep
  rw [←bitCount (46-s),←card_univ,←card_product]
  apply card_le_card_of_injOn (fun v => HighSource.Wide.replace (ticket v.1) s v.2)
  · intro v hv
    simp only [mem_coe,mem_product,mem_univ,and_true] at hv
    have u : v.1 ∈ Density.fiber T z := hv
    have p := spec v.1 u
    simp only [mem_coe,_root_.Uniform2754.OrderedStart.Pivot.pool,mem_filter,mem_univ,true_and]
    exact ⟨h s le_rfl (46-s) (ticket v.1) v.2 p.1,
      (HighSource.Wide.start k (ticket v.1) s v.2 le_rfl hi).trans p.2.2⟩
  intro v hv w hw eq
  simp only [mem_coe,mem_product,mem_univ,and_true] at hv
  have u := hv
  simp only [mem_coe,mem_product,mem_univ,and_true] at hw
  have r := hw
  have same := (mem_filter.mp u).2.trans (mem_filter.mp r).2.symm
  change HighSource.Wide.replace (ticket v.1) s v.2 =
    HighSource.Wide.replace (ticket w.1) s w.2 at eq
  apply Prod.ext
  · rw [←Density.restoreKey hi v.1,←Density.restoreKey hi w.1,same]
    congr 1
    funext i
    unfold Density.history
    rw [←(spec _ u).2.1,←(spec _ r).2.1]
    simp only [turnTape]
    rw [←HighSource.Wide.before (ticket v.1) s v.2 (by omega) (by omega),
        ←HighSource.Wide.before (ticket w.1) s w.2 (by omega) (by omega),eq]
  rw [←HighSource.Wide.extract k (ticket v.1) s v.2 (by omega),
    ←HighSource.Wide.extract k (ticket w.1) s w.2 (by omega),eq]

def density (s d : ℕ) (P : Ticket → Prop) : ℚ :=
  ((_root_.Uniform2754.OrderedStart.Pivot.pool P).card : ℚ) / 2^46 * _root_.Uniform2754.OrderedStart.Pivot.base (s-d)

theorem bound {B : ℕ} {y : Site} (hi : s ≤ 46) (lo : d ≤ s)
    (h : Exposed k d P) (rep : ∀ r ∈ T, represented k B s y P r) :
    Density.bounded s T (density s d P) := by
  intro z
  have a : ∃ a : Site, AnyCut.normal y B s a = z.1 :=
    (Fintype.bijective_iff_injective_and_card (AnyCut.normal y B s)).mpr
      ⟨fun a b e => (normalEq y B s a b).mp e,rfl⟩ |>.2 z.1
  obtain ⟨a,ha⟩ := a
  have first := inject (T:=T) hi (h.later lo) z a (by
    intro r hr
    obtain ⟨u,v⟩ := mem_filter.mp hr
    obtain ⟨x,hx,tape,site⟩ := rep r u
    exact ⟨x,hx,tape,(normalEq y B s _ _).mp
      (site.symm.trans ((congrArg Prod.fst v).trans ha.symm))⟩)
  let w := min (s-d) 11
  have endEq : s-w+w=s := by unfold w; omega
  have second := HighSource.Wide.pointCount k (a:=s-w) (n:=w) (by omega)
    (min_le_right _ _) a P (h _ (by unfold w; omega) _)
  rw [endEq] at second
  rw [_root_.Uniform2754.OrderedStart.Pivot.pool,filter_filter] at first
  have prod : ((Density.fiber T z).card : ℚ) * 2^(46-s) * 2^w ≤ (_root_.Uniform2754.OrderedStart.Pivot.pool P).card := by
    exact_mod_cast (Nat.mul_le_mul_right (2^w) first).trans second
  unfold density _root_.Uniform2754.OrderedStart.Pivot.base
  rw [mul_one_div,div_mul_eq_mul_div,div_mul_eq_mul_div,
    le_div_iff₀ (by positivity),le_div_iff₀ (by positivity),
    show (2:ℚ)^46 = 2^(46-s)*2^s by rw [←pow_add,Nat.sub_add_cancel hi]]
  have hp := mul_le_mul_of_nonneg_right prod (by positivity : (0:ℚ) ≤ 2^s)
  convert hp using 1
  unfold w
  ring

#print axioms bound
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
