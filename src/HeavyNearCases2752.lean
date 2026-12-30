import HeavyNearForced2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open Target Target.Owners
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (orient same size size_succ)
namespace NearArc
variable {q : ℕ} (k : Fin 3) (r : Ticket) (j : ℕ)

open GuardPower.Exchange PhysicalRanks
variable (l : Timeline) (N : Fin 5) (x : Core k) (hj : j < 36)

abbrev FreeKey := Σ m : Fin 6, Fin (m.val+1)

def normalCase (u : Index k l N q) : Option (Fin 6) → Prop
  | none => nearTag u.2.2.1 = 0
  | some m => nearTag u.2.2.1 = m.val+1 ∧ zeros (take j hj x.2) (m.val+1) = true ∧
      ∃ i, Named u.2.2 m.val i ∧ ¬ joins k l N x u i (j+1+m.val)

def forceCase (u : Index k l N q) (z : Fin 11) (b : Fin 4) (m : Fin 6) :=
  nearTag u.2.2.1 = m.val+1 ∧ zeros (take j hj x.2) (m.val+1) = true ∧
    j+m.val+1 = time z b ∧ ∃ i, Named u.2.2 m.val i ∧ joins k l N x u i (time z b)

def freeCase (u : Index k l N q) (z : Fin 11) (b : Fin 4) (w : FreeKey) :=
  nearTag u.2.2.1 = w.1.val+1 ∧ firstOne (take j hj x.2) w.2.val = true ∧
    j+w.2.val+1 = time z b

theorem to_date (t : ℕ) (ht : t < 44) : ∃ z b, t = time z b :=
  ⟨⟨t/4,by omega⟩,⟨t%4,by omega⟩,by simp only [time]; omega⟩

theorem alternative (u : Index k l N q) (e : Enumerated u.2.2.1) :
    (∃ m, normalCase k j l N x hj u m) ∨
    (∃ z b w, freeCase k j l N x hj u z b w) ∨
    (∃ z b m, forceCase k j l N x hj u z b m) := by
  have le := near_limit e
  rcases Nat.eq_zero_or_pos (nearTag u.2.2.1) with h|h
  · exact .inl ⟨none,h⟩
  let m : Fin 6 := ⟨nearTag u.2.2.1 - 1,by omega⟩
  have tag : nearTag u.2.2.1 = m.val+1 := by dsimp [m]; omega
  by_cases zero : zeros (take j hj x.2) (m.val+1) = true
  · obtain ⟨i,hi,_⟩ := name u.2.2 e tag
    by_cases yes : joins k l N x u i (j+1+m.val)
    · obtain ⟨z,b,hd⟩ := to_date (j+m.val+1) (by omega)
      exact .inr (.inr ⟨z,b,m,tag,zero,hd,i,hi,by rw [← hd,show j+m.val+1=j+1+m.val by omega]; exact yes⟩)
    exact .inl ⟨some m,tag,zero,i,hi,yes⟩
  have ex : ∃ i < m.val+1, firstOne (take j hj x.2) i = true := by
    by_contra! no
    have hs := split_one (take j hj x.2) (m.val+1)
    have hn := sum_eq_zero (s := range (m.val+1))
      (f := fun i => (firstOne (take j hj x.2) i).toNat)
      (fun i hi => by simp [no i (mem_range.mp hi)])
    rw [hn] at hs
    cases he : zeros (take j hj x.2) (m.val+1) <;> simp [he] at zero hs
  obtain ⟨i,hi,bit⟩ := ex
  obtain ⟨z,b,hd⟩ := to_date (j+i+1) (by omega)
  exact .inr (.inl ⟨z,b,⟨m,i,hi⟩,tag,bit,hd⟩)
end NearArc

end MarkerTerms

#print axioms MarkerTerms.NearArc.to_date
#print axioms MarkerTerms.NearArc.alternative
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
