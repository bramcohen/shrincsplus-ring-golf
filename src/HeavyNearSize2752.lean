import HeavyNearSeparate2752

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

namespace Target.Owners
open GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (k : Fin 3)

variable (v : Data) (l : Timeline) (f : Setting) (b : Fin 11 → Read.Word) (x : History l f)

theorem one_more (ok : ∀ z, (x z).2 ∈ pool v k z (l z) (f z) (b z))
    (o : Labels l f q) (U : Fin q → Finset ℕ) (m : Fin q → ℕ)
    (mem : ∀ z a, ∀ i ∈ localBits z (l z) (f z) (b z) (x z) a, 4*z.val+i.val ∈ U (o z a))
    (cap : ∀ i, (U i).card ≤ m i)
    (i : Fin q) (t : ℕ) (ht : t ∈ U i)
    (ne : ∀ u, coordinate l f b x o u ≠ (i,t)) :
    lengthRead l f b x + 1 + ∑ z, (plan v k l f z).extra ≤ ∑ i, m i := by
  let g : Option (Requests l f b x) → Σ j, ↥(U j)
    | none => ⟨i,t,ht⟩
    | some u => ⟨o u.1 u.2.1,4*u.1.val+u.2.2.val.val,mem _ _ _ u.2.2.property⟩
  let forget := fun y : Σ j, ↥(U j) => (y.1,y.2.val)
  have hg : Function.Injective g := by
    rintro (_|u) (_|w) h
    · rfl
    · exact (ne w (congrArg forget h.symm)).elim
    · exact (ne u (congrArg forget h)).elim
    · exact congrArg some (inject l f b x o (congrArg forget h))
  have h := Fintype.card_le_of_injective g hg
  rw [Fintype.card_option,count_requests k l f b x v ok] at h
  simp only [Fintype.card_sigma,Fintype.card_coe] at h
  rw [add_right_comm]
  exact h.trans (sum_le_sum fun j _ => cap j)

def Bonus (o : Labels l f q) (U : Fin q → Finset ℕ) :=
  ∃ (a : Bucket q) (r : Ticket) (i : Fin q) (t : ℕ), t ∈ U i ∧
    (∀ z u, Observed k a r z (o z u) (b z) ((x z).2 u)) ∧ Near k a r l f o i t

theorem count (ok : ∀ z, (x z).2 ∈ pool v k z (l z) (f z) (b z))
    (o : Labels l f q) (U : Fin q → Finset ℕ) (m : Fin q → ℕ)
    (mem : ∀ z a, ∀ i ∈ localBits z (l z) (f z) (b z) (x z) a, 4*z.val+i.val ∈ U (o z a))
    (cap : ∀ i, (U i).card ≤ m i)
    (near : Bool) (extra : near = true → Bonus k l f b x o U) :
    lengthRead l f b x + near.toNat + ∑ z, (plan v k l f z).extra ≤ ∑ i, m i := by
  cases near
  · exact size k l f b x v ok o U m mem cap
  obtain ⟨a,r,i,t,ht,obs,h⟩ := extra rfl
  exact one_more k v l f b x ok o U m mem cap i t ht
    (separate k a r l f o i t v b x ok obs h)

end Target.Owners

#print axioms Target.Owners.one_more
#print axioms Target.Owners.count
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
