import Alias29PinFlexClub
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable {i j : ℕ} {M A : ℚ} {U : Finset X} (h : Club p w U i j M)
include h
theorem Club.stamped {e : Pin} (hs : stamp w e) (c : Column) :
    ((U.filter fun x => extendedSite (p x) c e.1=e.2).card:ℚ) ≤ reused i j M := by
  let T := U.filter fun x => extendedSite (p x) c e.1=e.2
  rcases T.eq_empty_or_nonempty with empty|⟨v,hv⟩
  · change (T.card:ℚ) ≤ _
    rw [empty,card_empty,Nat.cast_zero]
    exact h.lowFee
  obtain ⟨mem,hit⟩ := mem_filter.mp hv
  obtain ⟨_,m,sm⟩ := h.mark mem
  have late := afterStamp h.first h.width m sm hs (c:=c) hit
  apply sparseCount (d:=min e.1 44) (p:=p)
  refine h.returnSite (y:=(p v).site (min e.1 44)) (filter_subset _ _) ?_ (min_le_right _ _) late
  intro x hx
  have k := (mem_filter.mp hx).2.trans hit.symm
  by_cases q : e.1 ≤ 44
  · simpa only [extendedSite,if_pos q,min_eq_left q] using k
  rw [min_eq_right (by omega : 44 ≤ e.1)]
  simp only [extendedSite,if_neg q] at k
  exact singleStep k
theorem Club.entry (l : 26 ≤ i) (total : (U.card:ℚ) ≤ A) :
    Input p w U .pending (fun b => if b then reused i j M else A) := by
  have a := h.first
  have b := h.width
  refine ⟨Or.inl rfl,?_,?_,?_,?_,?_⟩
  · intro e;cases e
    · exact (Nat.cast_nonneg _).trans total
    exact h.lowFee
  · intro v hv
    obtain ⟨_,m,sm⟩ := h.mark hv
    refine iff_of_false (fun he => ?_) (by decide)
    rw [show 36=i+1+(36-(i+1)) by omega] at he
    exact sm.ne (returnCenter m (by omega) (by omega) he).2
  · intro r v c
    by_cases e : r.toll=1
    · simpa only [e,decide_true,if_true] using h.run v e
    cases r with
    | dark =>
      have l : ((pool p w U .dark).card:ℚ) ≤ A :=
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans total
      simpa [bits8,Run.finalBit8,Run.first8,Run.toll] using l
    | initial n => cases n <;> simp [Run.atSlot,Event.central,Status.live] at c
    | _ => exact (e rfl).elim
  · intro y _
    exact sparseCount (h.returnSite (t:=44) (y:=y) (filter_subset _ _)
      (fun _ hx => (mem_filter.mp hx).2) le_rfl (by unfold lag;omega))
  intro e he
  rw [bandBox,←sum_boole,sum_product,sum_comm]
  simp only [sum_boole,if_true]
  refine (sum_le_sum (fun c _ => h.stamped he c)).trans ?_
  rw [sum_const,card_univ,cardColumn,nsmul_eq_mul,Nat.cast_ofNat,mul_comm]
#print axioms Club.entry

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
