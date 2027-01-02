import Uniform2752InteriorParamGuard

/-! Trace fields inherited from an actual draw. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
variable {k : Fin 3} {q : ℕ} {F : Family k q} {c : Case}
    {u : Program.Trace State 11} {x : Desc k q} {a : Bucket q} {r : Ticket}

theorem flag_fill (D : DrawData k q) (p : Choice q) (n : ℕ) :
    flag (fill D.base D.wit p) n = flag D.base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [flag,ih]
    rfl

theorem trace_fill (D : DrawData k q) (p : Choice q) (c : Case) :
    trace c (fill D.base D.wit p) = trace c D.base := by
  unfold trace
  simp only [flag_fill]
  rfl

theorem support_fields (nz : F.mass x a r ≠ 0) (c : Case) :
    F.E a r ∧ x.initCenters = (F.data a r).base.initCenters ∧
    trace c x = trace c (F.data a r).base := by
  unfold Family.mass at nz
  split at nz
  · rename_i event
    obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero nz
    have eq : fill (F.data a r).base (F.data a r).wit p = x := by
      by_contra ne
      exact hp (if_neg ne)
    rw [← eq]
    exact ⟨event,rfl,trace_fill _ _ _⟩
  · exact (nz rfl).elim

theorem final_change (x : Desc k q) : History.change x 11 = 0 := by
  unfold History.change
  dsimp only
  rw [if_pos (by omega)]
  cases x.compulsoryArr with
  | none => simp only [dif_neg (by omega : ¬ (1 ≤ x.nearCase.val ∧
      x.nearCase.val ≤ 6 ∧ 11 ≤ (x.date.val+x.nearCase.val)/4))]
  | some p =>
    obtain ⟨t,i⟩ := p
    simp only [dif_neg (by omega : ¬ (11 ≤ t.val / 4 ∧ x.date.val < t.val ∧
      t.val ≤ x.date.val+6))]

def DrawBounds (F : Family k q) : Prop :=
  ∀ a r, F.E a r →
    let t := (F.data a r).base
    t.initCenters.card = (t.blockCenters 0).val ∧
    ((flag t 11).val = 0 ∨ (flag t 11).val = 4) ∧ (t.blockCenters (Fin.last 11)).val ≤ 12

theorem terminal_good (fields : DrawBounds F) (live : supported F c u) :
    goodEnd (vert u.1 u.2 (Fin.last 11)) := by
  obtain ⟨t,mem,a,r,nz⟩ := live
  obtain ⟨event,_,eq⟩ := support_fields nz c
  obtain ⟨_,flags,count⟩ := fields a r event
  rw [← (mem_filter.mp mem).2,eq]
  change (History.change (F.data a r).base 11).val = 0 ∧ _
  exact ⟨by simp [final_change],flags,count,rfl⟩

def pairOf (offset : Bucket q → Ticket → Fin q → Fin 6)
    (t : Desc k q) (a : Bucket q) (r : Ticket) : Finset (Fin q) × Offsets :=
  (t.initCenters,⟨t.guardPerm.1,fun i => offset a r (t.guardPerm.2.1 i)⟩)

theorem pair_mem (fields : DrawBounds F) (offset : Bucket q → Ticket → Fin q → Fin 6)
    (mem : x ∈ members F c u) (nz : F.mass x a r ≠ 0) :
    pairOf offset x a r ∈ choices q u.1.2.2.1.val univ := by
  obtain ⟨event,init,eq⟩ := support_fields nz c
  refine mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,mem_univ _⟩
  change x.initCenters.card = _
  rw [init,← (mem_filter.mp mem).2,eq]
  exact (fields a r event).1

#print axioms flag_fill
#print axioms trace_fill
#print axioms support_fields
#print axioms final_change
#print axioms terminal_good
#print axioms pair_mem
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
