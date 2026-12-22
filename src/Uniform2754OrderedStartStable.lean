import Uniform2754OrderedStartSeeds
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Forest.Physical.Start
open Coins Coins.Account Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths Coins.Account.CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open HighSource.Return.OrbitBill

open _root_.Short2755.Primary.RootGame.Alias29 (Site)

open _root_.Uniform2754.OrderedStart.Pivot (pool base)

namespace Seeds

variable {k : Fin 3} {d s : ℕ} {P : Ticket → Prop} {T : Finset Seed}


variable {B : ℕ} {y : Site}

def family (k : Fin 3) (B s : ℕ) (y : Site) (P : Ticket → Prop) :=
  univ.filter (represented k B s y P)

theorem sizeBound (hi : s ≤ 46) (rep : ∀ r ∈ T, represented k B s y P r) :
    T.card ≤ (_root_.Uniform2754.OrderedStart.Pivot.pool P).card := by
  unfold represented at rep
  choose! ticket spec using rep
  apply card_le_card_of_injOn ticket
  · intro r hr
    simp only [mem_coe,_root_.Uniform2754.OrderedStart.Pivot.pool,mem_filter,mem_univ,true_and]
    exact (spec r hr).1
  intro r hr v hv e
  obtain ⟨_,a,c⟩ := spec r hr
  obtain ⟨_,g,j⟩ := spec v hv
  rw [e] at a c
  have tapes := a.symm.trans g
  have sites := c.trans j.symm
  rw [←Density.restoreKey hi r,←Density.restoreKey hi v]
  unfold Density.key Density.history
  rw [tapes,sites]

def tailBits (u : Coins.Pair) : Bits 2 := fun i => if i.val = 0 then u.1 else u.2

theorem changeTail (x : Ticket) (u : Coins.Pair) :
    turnTape (HighSource.Wide.replace x 44 (tailBits u)) = Coins.swapEnds (turnTape x) u := by
  funext i
  by_cases a : i.val = 1
  · have m : i = 1 := Fin.ext a
    subst i
    change (HighSource.Wide.draw (HighSource.Wide.replace x 44 (tailBits u))).2.1 44 = u.1
    rw [HighSource.Wide.replace,Equiv.apply_symm_apply]
    rfl
  by_cases b : i.val = 0
  · have m : i = 0 := Fin.ext b
    subst i
    change (HighSource.Wide.draw (HighSource.Wide.replace x 44 (tailBits u))).2.1 45 = u.2
    rw [HighSource.Wide.replace,Equiv.apply_symm_apply]
    rfl
  simp only [Coins.swapEnds,if_neg a,if_neg b,turnTape]
  exact HighSource.Wide.before _ _ _ (by omega) (by omega)

set_option linter.constructorNameAsVariable false in
/-- The two bonus turns can be resampled after the census. -/
theorem familyStable (hi : s ≤ 44) (h : Exposed k s P) :
    Coins.stable (family k B s y P) := by
  intro r hr u
  simp only [family,mem_filter,mem_univ,true_and,represented] at hr ⊢
  obtain ⟨x,hx,tape,site⟩ := hr
  refine ⟨HighSource.Wide.replace x 44 (tailBits u),
    h 44 hi _ _ _ hx,?_,?_⟩
  · rw [changeTail,tape]
    rfl
  rw [HighSource.Wide.start _ _ _ _ hi (by omega)]
  exact (Coins.swapSite r.2 u r.1 hi).trans site

#print axioms sizeBound
#print axioms familyStable
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
