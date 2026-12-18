import Uniform2754ChainRepairPhysicalFlow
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
open Paired Wide.Repair.Hybrid

def live (a w : Contacts.Path) (s : ℕ) := (Reentry.slot a w s 0).central
def far (c : Account) (t : ℕ) := decide (distant t c)

theorem due {c : Account} {t : ℕ} (h : far c t=true) : distant t c := of_decide_eq_true h

def choose (s : ℕ) (c : Account) (r : Run) (vs : List Visit) :=
  if r=.dark then
    match vs with
    | [] => Act.idle
    | v::_ => Act.ticket v (far c (v.date+1+v.grade))
  else Act.direct r (far c (s+r.first))

theorem doneHot (r : Run) (M : ℚ) : (ordinary (Credit.done s r M)).hot=(r.atSlot 3).live := by
  unfold Credit.done
  split
  · exact Eq.symm (by assumption)
  exact Eq.symm (Bool.eq_false_iff.mpr (by assumption))

theorem chooseReal {c : Account} {r : Run} {vs : List Visit}
    (start : c.hot=live a w s) (m : Models a w s r)
    (marks : ∀ v∈vs,v.block=s ∧ v.holds a w) :
    let x := choose s c r vs
    x.allowed s c ∧ x.real s a w ∧ (x.target s c).hot = live a w (s+4) := by
  have eq : c.hot=(r.atSlot 0).central := by rw [start,live,m.2 0 (by decide)]
  have fin : (r.atSlot 3).live = live a w (s+4) := by
    rw [←m.2 3 (by decide),carry]
    rfl
  unfold choose
  split
  · subst r
    change c.hot=false at eq
    change false=live a w (s+4) at fin
    cases vs with
    | nil => exact ⟨eq,trivial,eq.trans fin⟩
    | cons v vs =>
      have q := marks v List.mem_cons_self
      exact ⟨⟨eq,q.1,due⟩,q.2,fin⟩
  rename_i nz
  exact ⟨⟨eq,m.1,nz,due⟩,m,(doneHot r _).trans fin⟩

#print axioms chooseReal
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

