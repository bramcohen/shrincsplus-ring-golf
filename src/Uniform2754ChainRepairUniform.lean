import Uniform2754ChainRepairClosing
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
variable {D : Finset Seed} {T K : Finset (Fin n)} {S : Fin n → Finset Seed}

theorem uniformRun {r : Run} (v : r.valid8) (e : r≠.dark) :
    ((Reentry.Partial.pool play w D r).card:ℚ) ≤ bits8 r * (2^46:ℚ) := by
  obtain ⟨_,l,b⟩ := Run.span8 v e
  let U := Reentry.Partial.pool play w D r
  have m (x : Seed) (h : x∈U) : Models8 (play x) w r := (mem_filter.mp h).2
  have q : Sparse play blank U (36+r.first8) (2^46) := by
    apply freeSource (by omega)
    intro x hx y hy
    by_cases p : r.toll=1
    · exact (prescribedSite8 (m x hx) p).trans (prescribedSite8 (m y hy) p).symm
    have f : r.first8=0 ∧ (r.atSlot 0).central=true := by
      cases r <;> simp [Run.toll,Run.first8,Run.atSlot,Reentry.Event.central] at p e ⊢
      split_ifs <;> first | rfl | omega
    rw [f.1,Nat.add_zero]
    exact ((center8 (m x hx)).mpr f.2).trans ((center8 (m y hy)).mpr f.2).symm
  rw [bits8,div_mul_eq_mul_div,one_mul]
  exact longPrice v e q (Subset.refl _) m

theorem uniformStamp (w : Contacts.Path) (D : Finset Seed) (e : Pin) (c : Aux) :
    ((D.filter fun x => extendedSite (play x) c e.1=e.2).card:ℚ) ≤ (2^46:ℚ) := by
  apply sparseCount (d:=min e.1 44) (p:=play)
  apply freeSource (by omega)
  intro x hx y hy
  have q := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  by_cases l : e.1≤44
  · simpa only [extendedSite,if_pos l,min_eq_left l] using q
  simp only [extendedSite,if_neg l] at q
  rw [min_eq_right (by omega : 44≤e.1)]
  exact singleStep q

def crude (D : Finset Seed) (g : Status) (e : Bool) : ℚ :=
  if e ∨ g.live then 2^46 else max D.card (2^46:ℚ)

theorem uniformInput {g : Status} (h : g=.pending ∨ g=.centered)
    (j : ∀ x∈D,(play x).site 36=w.site 36 ↔ g.live=true) :
    Flex.Input play w D g (crude D g) := by
  refine ⟨h,?_,j,?_,?_,?_⟩
  · intro e;unfold crude;split <;> positivity
  · intro r v l
    by_cases e : r=.dark
    · subst r
      have hg : g.live=false := l.symm
      have a : ((Reentry.Partial.pool play w D .dark).card:ℚ) ≤ max (D.card:ℚ) (2^46:ℚ) :=
        (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (le_max_left _ _)
      simpa [bits8,Run.toll,Run.first8,Run.finalBit8,crude,hg] using a
    refine (uniformRun v e).trans (mul_le_mul_of_nonneg_left ?_ (by unfold bits8;positivity))
    unfold crude;split;exact le_rfl;exact le_max_right _ _
  · intro y _
    simp only [crude,true_or,if_true]
    exact sparseCount (freeSource (d:=44) le_rfl fun _ m _ u =>
      (mem_filter.mp m).2.trans (mem_filter.mp u).2.symm)
  intro e _
  rw [bandBox,←sum_boole,sum_product,sum_comm]
  simp only [sum_boole,crude,true_or,if_true]
  refine (sum_le_sum (fun c _ => uniformStamp w D e c)).trans ?_
  rw [sum_const,card_univ,cardColumn,nsmul_eq_mul,Nat.cast_ofNat,mul_comm]
#print axioms uniformInput
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

