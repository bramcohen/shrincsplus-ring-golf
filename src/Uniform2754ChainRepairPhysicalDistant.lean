import Uniform2754ChainRepairPhysicalStored
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {X : Type} [DecidableEq X] {p : X → Path} {w : Path} {A V : Finset X}
    {i j n k r : ℕ} {M : ℚ}
namespace Distant
variable {N : ℚ}
    (late : ∀ {V : Finset X} {t : ℕ} {y : Site}, 36≤t → t≤44 → V⊆A →
      (∀ x∈V,(p x).site t=y) → Sparse p blank V t M)
include late
theorem nn (w : Path) : 0 ≤ M := by
  exact sparseNonneg p (late (V:=∅) (t:=44) (y:=w.site 0) (by decide) le_rfl
    (empty_subset _) (by simp))
theorem run {r : Run} (v : r.valid8) (e : r.toll=1) :
    ((pool p w A r).card:ℚ) ≤ bits8 r * (M) := by
  have d : r ≠ .dark := by rintro rfl; contradiction
  obtain ⟨_,l,k⟩ := Run.span8 v d
  have k1 := late (V:=pool p w A r) (t:=36+r.first8) (by omega) (by omega)
    (filter_subset _ _) (fun _ hx => prescribedSite8 (w:=w) (mem_filter.mp hx).2 e)
  rw [bits8,mul_comm,←mul_div_assoc,mul_one]
  exact longPrice v d k1 (Subset.refl _) (w:=w) (fun _ hx => (mem_filter.mp hx).2)

theorem stamped {e : Pin} (hs : stamp w e) (c : Column) :
    ((A.filter fun x => extendedSite (p x) c e.1=e.2).card:ℚ) ≤ M := by
  let T := A.filter fun x => extendedSite (p x) c e.1=e.2
  rcases T.eq_empty_or_nonempty with empty|⟨v,hv⟩
  · change (T.card:ℚ) ≤ _
    rw [empty,card_empty,Nat.cast_zero]
    exact nn late w
  obtain ⟨_,hit⟩ := mem_filter.mp hv
  apply sparseCount (d:=min e.1 44) (p:=p)
  have lo : 36 ≤ min e.1 44 := by
    obtain ⟨d,r,br,x,lx,hx,rfl⟩ := hs
    simp only [le_min_iff,letter];omega
  refine late (y:=(p v).site (min e.1 44)) lo (min_le_right _ _) (filter_subset _ _) ?_
  · intro x hx
    have k := (mem_filter.mp hx).2.trans hit.symm
    by_cases q : e.1 ≤ 44
    · simpa only [extendedSite,if_pos q,min_eq_left q] using k
    rw [min_eq_right (by omega : 44 ≤ e.1)]
    simp only [extendedSite,if_neg q] at k
    exact singleStep k
theorem input (base : (A.card:ℚ) ≤ N) (l : ∀ x∈A,(p x).site 36≠w.site 36) :
    Input p w A .pending (fun b => if b then M else N) := by
  refine ⟨Or.inl rfl,?_,?_,?_,?_,?_⟩
  · intro e;cases e
    · exact (Nat.cast_nonneg _).trans base
    exact nn late w
  · intro v hv
    exact iff_of_false (l v hv) (by decide)
  · intro r v c
    by_cases e : r.toll=1
    · simpa only [e,decide_true,if_true] using run late v e
    cases r with
    | dark =>
      have low : ((pool p w A .dark).card:ℚ) ≤ N :=
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans base
      simpa [bits8,Run.finalBit8,Run.first8,Run.toll] using low
    | initial n => cases n <;> simp [Run.atSlot,Event.central,Status.live] at c
    | _ => exact (e rfl).elim
  · intro y _
    exact sparseCount (late (t:=44) (y:=y) (by decide) le_rfl (filter_subset _ _)
      (fun _ hx => (mem_filter.mp hx).2))
  intro e he
  rw [bandBox,←sum_boole,sum_product,sum_comm]
  simp only [sum_boole,if_true]
  refine (sum_le_sum (fun c _ => stamped late he c)).trans ?_
  rw [sum_const,card_univ,cardColumn,nsmul_eq_mul,Nat.cast_ofNat,mul_comm]
#print axioms input
end Distant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
