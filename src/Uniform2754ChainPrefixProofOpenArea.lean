import Uniform2754ChainPrefixProofOpenVisible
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


namespace SheetMass
variable {S : Finset Spot}

variable {X : Type} [DecidableEq X]



theorem finalSlots {f : FrameOf} {p : Tapes (Fin n)} {t h : ℕ} {g : ℤ}
    (roots : Many.roots f p t h g) (pos : 0 < g) (last : h=1 ∨ h=2)
    (small : g*size h ≤ 1024) :
    ∃ U ⊆ slotsHere g h, g.toNat+1 ≤ U.card ∧ licensed f p t g U := by
  have blocked (z : ℤ) (lo : 0 ≤ z) (hi : z < g*size h) : Many.blocked f p t g h z := by
    rcases Many.frontier f p t g roots h le_rfl z lo hi with a|⟨y,_,m,e⟩
    · exact a
    rw [Nat.sub_self] at m
    exact False.elim (e m)
  have zero : OrbitLimits.unpaid f p t h g = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun z hz => ?_
    obtain ⟨a,b⟩ := mem_filter.mp hz
    exact b (blocked z (mem_Ico.mp a).1 (mem_Ico.mp a).2)
  let U := occupied f p t h g
  refine ⟨U,filter_subset _ _,?_,assignSlots pos small⟩
  have area := slotArea (f:=f) (p:=p) (t:=t) (h:=h) (g:=g)
  rw [zero,card_empty,zero_add] at area
  have cover : (∑ z ∈ U, slotWeight g h z) < ∑ _z ∈ U, (size h).toNat := by
    apply sum_lt_sum
    · intro z hz
      have b := ((slotsMem _).mp (mem_filter.mp hz).1).1
      have a : z.1 = 0 ∨ z.1 = 1 := by omega
      unfold slotWeight
      rcases last with rfl|rfl <;> rcases a with a|a <;> rw [a] <;> split <;> decide
    obtain ⟨i,hi,x,a,m,b,c⟩ := blocked 0 le_rfl (mul_pos pos (size_pos _))
    have hx : x = 0 := by
      have u := m.1
      have v := size_pos (h-i-1)
      by_contra ne
      exact (not_lt_of_ge b) (mul_pos (by omega) v)
    subst x
    refine ⟨(i,0),mem_filter.mpr ⟨(slotsMem _).mpr ⟨hi,m.1,m.2.1⟩,a,m⟩,?_⟩
    have a0 : i = 0 ∨ i = 1 := by omega
    simp only [slotWeight,true_or,if_true]
    rcases last with rfl|rfl <;> rcases a0 with rfl|rfl <;> decide
  rw [sum_const,smul_eq_mul] at cover
  have a := area.trans_lt cover
  rw [Int.toNat_mul pos.le (by have hh : 0 < size h := size_pos h; omega)] at a
  exact Nat.succ_le_of_lt (lt_of_mul_lt_mul_right a (Nat.zero_le _))
#print axioms finalSlots
end SheetMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
