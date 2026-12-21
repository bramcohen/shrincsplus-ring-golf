import Uniform2754OrderedOuterVisit
import Uniform2754OrderedOuterCarry
import Uniform2754OrderedOuterOverlap
import Uniform2754OrderedPartialExpansion
import Alias29PinWord
import Uniform2754ChainOrderedProofRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired

namespace Continuing
variable {s : ℕ}

namespace Outer
open Reentry.Partial
variable {I : Type} [DecidableEq I] {P : I → Path} {p : Fin 44} {g t : ℕ}

open Contacts.Wave
variable [Fintype I] {q cert J : ℕ}

def claimed (t J : ℕ) (w a : Path) (v : ℕ) : Prop :=
  ∃ r ≤ J, ∃ y, markAt a w t r y ∧ y < size r ∧ y ≤ size r / 2 ∧
    v = Wave.amount 512 10 r y - 2^(9-J)

def funded (t J q cert : ℕ) (w : Path) (a : I → Path) : Prop :=
  ∃ (S : Finset I) (weight : I → ℕ), Wave.threshold q cert (t+1) J ≤ ∑ i ∈ S, weight i ∧
    ∀ i ∈ S, 0 < weight i ∧ claimed t J w (a i) (weight i)

theorem original (w : Path) (P : I → Path)
    (b : PhysicalRanks.Column) (c : I → PhysicalRanks.Column)
    (hi : t+1 ≤ 36) (n : Fintype.card I ≤ q) (valid : Wave.valid q cert)
    (u : J ≤ 8)
    (join : PartialWord.repairAt t w P b c)
    (absent : ¬ Visited (paths P) (t+1) (Sibling w t)) : funded t J q cert w P := by
  let p := paths (fun i => completePath (P i) (c i))
  let f := Reentry.Partial.frame w t
  have atRoot : Joined p (46-(t+1)) (t+1) f.site := by
    unfold PartialWord.repairAt at join
    rw [plays _ _ (by omega)] at join
    rw [show 46-(t+1)=45-t by omega]
    exact join
  have missing : ¬ Visited p (t+1) f.site := by
    rintro ⟨i,h⟩
    change (completePath (P i) (c i)).site (t+1) = _ at h
    rw [upTo _ _ (by omega)] at h
    exact absent ⟨i,h⟩
  obtain ⟨S,sel,marks⟩ := Wave.outer atRoot missing hi n valid J
  refine ⟨S,Wave.score f p (t+1) J,sel.paid,?_⟩
  intro i hi'
  obtain ⟨r,l,y,m,_,v,small⟩ := marks i hi'
  have z := sel.paid
  have a := sel.trim i hi'
  refine ⟨by omega,r,l,y,⟨m.1,m.2.1,?_⟩,by have := size_pos r;omega,small,v⟩
  have sit := m.2.2
  change f.atSite r ((completePath (P i) (c i)).site (t+1+r)) (1024+y) at sit
  rw [upTo _ _ (by omega)] at sit
  exact sit
#print axioms original
end Outer
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
