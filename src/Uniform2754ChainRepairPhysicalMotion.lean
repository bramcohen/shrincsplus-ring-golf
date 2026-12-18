import Uniform2754ChainRepairPhysicalAccount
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid
variable {D : Finset Seed} {R : Run} {u : Visit} {M : ℚ} {c : Account}

theorem run (h : c.valid w s D) (key : c.hot=(R.atSlot 0).central)
    (stop : s+4≤36) (v : R.valid) (nz : R≠.dark)
    (m : ∀ x∈D,Models (play x) w s R) (b : Bool)
    (far : b=true → distant (s+R.first) c) :
    valid w (s+4) D (.ordinary (Credit.done s R (price c b))) := by
  apply afterDirect
  have toll (z : (R.atSlot 0).central=false) : R.toll=1 := by
    cases R <;> simp [Run.atSlot,Run.toll,Reentry.Event.central] at z nz ⊢
    split_ifs at z <;> simp at z <;> omega
  cases c with
  | ordinary C =>
    cases C with
    | fresh =>
      cases b
      · exact Credit.fromFree v nz stop m
      exact False.elim (far rfl)
    | center M =>
      cases b
      · exact Credit.fromCenter h v nz stop m key.symm
      exact False.elim (far rfl)
    | pin => contradiction
    | gone i M =>
      change i ≤ s ∧ Depart w D i M at h
      exact h.2.visitRun h.1 stop v (toll key.symm) m b far
  | marked u M =>
    have k := toll key.symm
    obtain ⟨first,keep⟩ := h
    apply Credit.afterRun v nz stop m
    apply paidAt m nz v (by omega)
    obtain ⟨_,_,_⟩ := Run.span v nz
    have place (x) (hx : x∈D) := (Reentry.contact (m x hx) k).2
    cases b
    · refine keep.ordinary (by omega) (Subset.refl _) place ?_
      exact fun x hx => Or.inl (Or.inl ⟨by omega,usedAlias _ _ (Reentry.contact (m x hx) k).1⟩)
    have a : u.date+13 ≤ s+R.first := far rfl
    exact keep.later (by omega) (Subset.refl _) place (by omega)

theorem stay (h : c.valid w s D) (key : c.hot=false) : valid w (s+4) D c := by
  cases c with
  | ordinary C =>
    cases C with
    | fresh => trivial
    | center => contradiction
    | pin => contradiction
    | gone d M =>
      change d ≤ s ∧ Depart w D d M at h
      exact ⟨by omega,h.2⟩
  | marked u M =>
    obtain ⟨lo,v⟩ := h
    exact ⟨by omega,v⟩

theorem mark (h : c.valid w s D) (key : c.hot=false)
    (b : Bool) (ord : u.block=s)
    (far : b=true → distant (u.date+1+u.grade) c)
    (real : ∀ x∈D,u.holds (play x) w) :
    valid w (s+4) D (.marked u (price c b)) :=
  ⟨by unfold Visit.date;omega,pin h key b (by unfold Visit.date;omega) far real⟩

#print axioms run
#print axioms mark
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

