import HeavyOwnerLane2752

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

variable (l : Timeline) (f : Setting) (b : Fin 11 → Read.Word) (x : History l f)

abbrev Requests := Σ z : Fin 11, Σ a : Lane (l z) (f z),
  ↥(localBits z (l z) (f z) (b z) (x z) a)

theorem count_requests (v : Data) (ok : ∀ z, (x z).2 ∈ pool v k z (l z) (f z) (b z)) :
    Fintype.card (Requests l f b x) =
      lengthRead l f b x + ∑ z, (plan v k l f z).extra := by
  simp only [Requests,Fintype.card_sigma,Fintype.card_coe]
  rw [lengthRead,← sum_add_distrib]
  exact sum_congr rfl fun z _ => local_total k v z (l z) (f z) (b z) (x z) (ok z)

abbrev Labels (q : ℕ) := ∀ z, Lane (l z) (f z) ↪ Fin q

def coordinate (o : Labels l f q) (u : Requests l f b x) :=
  (o u.1 u.2.1,4*u.1.val+u.2.2.val.val)

theorem inject (o : Labels l f q) : Function.Injective (coordinate l f b x o) := by
  rintro ⟨z,a,i⟩ ⟨w,c,j⟩ h
  obtain ⟨e,d⟩ := Prod.mk.inj h
  change 4*z.val + i.val.val = 4*w.val + j.val.val at d
  have zw : z = w := Fin.ext (by omega)
  subst w
  have ac : a = c := (o z).injective e
  subst c
  have ij : i = j := Subtype.ext (Fin.ext (by omega))
  subst j
  rfl

theorem size (v : Data) (ok : ∀ z, (x z).2 ∈ pool v k z (l z) (f z) (b z))
    (o : Labels l f q) (U : Fin q → Finset ℕ) (m : Fin q → ℕ)
    (mem : ∀ z a, ∀ i ∈ localBits z (l z) (f z) (b z) (x z) a, 4*z.val+i.val ∈ U (o z a))
    (cap : ∀ i, (U i).card ≤ m i) :
    lengthRead l f b x + ∑ z, (plan v k l f z).extra ≤ ∑ i, m i := by
  let g : Requests l f b x → Σ i, ↥(U i) := fun u =>
    ⟨o u.1 u.2.1,4*u.1.val+u.2.2.val.val,mem _ _ _ u.2.2.property⟩
  have hg : Function.Injective g := fun _ _ e =>
    inject l f b x o (congrArg (fun y : Σ i, ↥(U i) => (y.1,y.2.val)) e)
  rw [← count_requests k l f b x v ok]
  refine (Fintype.card_le_of_injective g hg).trans ?_
  simp only [Fintype.card_sigma,Fintype.card_coe]
  exact sum_le_sum fun i _ => cap i

end Target.Owners

#print axioms Target.Owners.count_requests
#print axioms Target.Owners.inject
#print axioms Target.Owners.size
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
