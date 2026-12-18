import Uniform2754ChainRepairLater
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open PhysicalRanks Paired
variable {D : Finset Seed} {M : ℚ} {d : ℕ}
namespace Depart
variable (u : Depart w D d M)
include u

theorem stamped {e : Pin} (hs : Flex.stamp w e) (c : Aux) :
    ((D.filter fun x => extendedSite (play x) c e.1=e.2).card:ℚ) ≤ again d M := by
  have a := u.age
  apply sparseCount (p:=play) (d:=min e.1 44)
  refine u.atSite (filter_subset _ _) (by omega) ?_ ?_
  · intro x j
    obtain ⟨m,k⟩ := mem_filter.mp j
    by_cases high : 44≤e.1
    · unfold directLag;omega
    have h : e.1≤44 := by omega
    rw [extendedSite,if_pos h] at k
    rw [min_eq_left h]
    obtain ⟨i,r,b,y,g,l,rfl⟩ := hs
    change d+directLag d ≤ 36+i.val+1+r
    have t := size_pos r
    have e : markAt (play x) w (36+i.val) r y := by
      refine ⟨g,by omega,?_⟩
      change (Reentry.Partial.frame w (36+i.val)).atSite r
        ((play x).site (36+i.val+1+r)) (1024+y)
      change (play x).site (36+i.val+1+r)=_ at k
      rw [k]; exact atTarget ..
    have := (Reentry.Partial.limits (i:=36+i.val) (j:=r) (x:=y)
      (rev:= !w.dir (36+i.val)) (by omega) (u.away _ m) e).2.1 le_rfl
    unfold directLag;omega
  intro x hx y hy
  have q := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  by_cases l : e.1≤44
  · simpa only [extendedSite,if_pos l,min_eq_left l] using q
  simp only [extendedSite,if_neg l] at q
  rw [min_eq_right (by omega : 44≤e.1)]
  exact singleStep q

theorem input (start : ∀ x∈D,(play x).site 36≠w.site 36) :
    Flex.Input play w D .pending (fun b => if b then again d M else M) := by
  have a := u.age
  refine ⟨Or.inl rfl,?_,fun x j => iff_of_false (start x j) (by decide),?_,?_,?_⟩
  · intro e;cases e
    · exact sparseNonneg play u.sparse
    exact u.cost
  · intro r v c
    by_cases e : r.toll=1
    · simpa only [e,decide_true,if_true] using u.run v e
    cases r with
    | dark =>
      have low : ((Reentry.Partial.pool play w D .dark).card:ℚ) ≤ M :=
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (sparseCount u.sparse)
      simpa [bits8,Run.finalBit8,Run.first8,Run.toll] using low
    | initial n => cases n <;> simp [Run.atSlot,Reentry.Event.central,Status.live] at c
    | _ => exact (e rfl).elim
  · intro y _
    exact sparseCount (u.atSite (t:=44) (filter_subset _ _) le_rfl
      (fun _ _ => by unfold directLag;omega)
      (fun _ m _ v => (mem_filter.mp m).2.trans (mem_filter.mp v).2.symm))
  intro e he
  rw [bandBox,←sum_boole,sum_product,sum_comm]
  simp only [sum_boole,if_true]
  refine (sum_le_sum (fun c _ => u.stamped he c)).trans ?_
  rw [sum_const,card_univ,cardColumn,nsmul_eq_mul,Nat.cast_ofNat,mul_comm]
#print axioms input
end Depart
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

