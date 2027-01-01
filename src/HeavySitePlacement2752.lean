import HeavySiteOffers2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X : Type} [Fintype X] [DecidableEq X]

namespace Ledger
open _root_.Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook.WordTariff.Histories.MarkerTerms.NearArc
open Uniform2752InteriorBandRates
variable (I : Uniform2752InteriorBandRates.Inputs) (s : ℕ) (z : Bool)

open BandSites Sieve.Columns
variable (p : Path) (j : Slot) (y : BandSites.Site)

theorem alternate_placed (a d y : ℕ)
    (h : Alternate (p.site a).val y d) : placed p a d y := by
  obtain ⟨z,lo,hi,e⟩ := h
  have eq : (z.toNat : ℤ) = z := Int.toNat_of_nonneg lo
  refine ⟨z.toNat,?_,?_⟩
  · unfold Geometry.size at hi
    exact_mod_cast (eq.le.trans hi)
  have g : (y : ℤ) % 2049 =
      (((p.site a).val : ℤ) * 2^d + 1024 + z.toNat) % 2049 := by
    unfold Geometry.same Geometry.size at e
    rw [eq,mul_comm]
    omega
  exact_mod_cast g

structure Physical : Prop where
  real : (target p).Realizes j y
  first : ∀ t i, y.role = .first t i → placed p t.val (i.val+1) y.point.val
  far : y.role = .guard → distant p y.role.date y.point.val

theorem send_of_role (h : Physical p j y) (t : Slot) (own : y.role.root = some t) :
    sends p t y := by
  have r := h.real
  unfold Sieve.Columns.Target.Realizes at r
  cases e : y.role <;> rw [e] at r <;> simp [Role.root] at own
  · rename_i u
    subst u
    exact ⟨0,alternate_placed p _ _ _ (at_root _ r),by rw [e,Role.date]⟩
  · rename_i u
    subst u
    refine ⟨1,alternate_placed p _ _ _ ?_,by rw [e,Role.date]⟩
    apply Sieve.Columns.outer (p.dir t.val)
    dsimp only at r
    rw [(target p).follows] at r
    simpa [target,Geometry.child] using r
  · rename_i u i
    subst u
    obtain ⟨x,l,b,g⟩ := r
    exact ⟨i.val+2,alternate_placed p _ _ _ (Sieve.Columns.marker _ l b g),
      by rw [e,Role.date]; omega⟩
  rename_i u i
  subst u
  exact ⟨i.val+1,h.first t i e,by rw [e,Role.date]; omega⟩

theorem receive_of_role (h : Physical p j y) : receives p y := by
  unfold receives
  split
  · exact h.far (by assumption)
  rename_i ng
  cases own : y.role.root with
  | some t =>
    obtain ⟨a,g,e⟩ := send_of_role p j y h t own
    have hi := (Role.window own).2
    exact ⟨t.val,a,g,e.symm,by omega⟩
  | none =>
    have r := h.real
    unfold Sieve.Columns.Target.Realizes at r
    cases e : y.role <;> simp [e,Role.root] at own ng
    rename_i t
    rw [e] at r
    exact ⟨t.val,0,alternate_placed p _ _ _ (at_root _ r),by rw [e,Role.date],by decide⟩
end Ledger

#print axioms Ledger.alternate_placed
#print axioms Ledger.send_of_role
#print axioms Ledger.receive_of_role
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
