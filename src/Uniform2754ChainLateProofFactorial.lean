import Uniform2754ChainLateProofHistogram
import Mathlib.Data.Fintype.Perm
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable {B : Type} [Fintype B] [DecidableEq B]

abbrev Fibre (g : Fin n → B) (v : B) := {i // g i = v}
abbrev Class (n : ℕ) (h : B → ℕ) := {g : Fin n → B // freq g = h}
abbrev Labelling (h : B → ℕ) (g : Fin n → B) := ∀ v : B, Fibre g v ≃ Fin (h v)

theorem fibreSize (g : Fin n → B) (v : B) :
    Fintype.card (Fibre g v) = freq g v := by
  exact Fintype.card_subtype _

def arrange (g : Fin n → B) (h : B → ℕ) (e : Labelling h g) :
    Fin n ≃ Σ v : B, Fin (h v) :=
  (Equiv.sigmaFiberEquiv g).symm.trans (Equiv.sigmaCongrRight e)

theorem arrangeInj (h : B → ℕ) :
    Function.Injective (fun a : Σ g : Class n h, Labelling h g.val => arrange a.1.val h a.2) := by
  rintro ⟨⟨g,hg⟩,e⟩ ⟨⟨f,hf⟩,d⟩ eq
  change arrange g h e = arrange f h d at eq
  have same : g=f := by
    funext i
    exact congrArg Sigma.fst (DFunLike.congr_fun eq i)
  subst f
  have sameE : e=d := by
    funext v
    apply Equiv.ext
    rintro ⟨i,rfl⟩
    have z : (⟨g i,e (g i) ⟨i,rfl⟩⟩ : Σ v : B, Fin (h v)) =
        ⟨g i,d (g i) ⟨i,rfl⟩⟩ := DFunLike.congr_fun eq i
    exact eq_of_heq (Sigma.mk.inj z).2
  subst d
  rfl

theorem factorialBound (n : ℕ) (h : B → ℕ) (mem : h ∈ bins n B) :
    classSize n h * (∏ v, Nat.factorial (h v)) ≤ Nat.factorial n := by
  have nonempty (g : Class n h) (v : B) : Nonempty (Fibre g.val v ≃ Fin (h v)) := by
    apply Fintype.card_eq.mp
    rw [fibreSize,Fintype.card_fin,g.property]
  let e (g : Class n h) (v : B) := (nonempty g v).some
  have c (g : Class n h) : Fintype.card (Labelling h g.val) = ∏ v, Nat.factorial (h v) := by
    rw [Fintype.card_pi]
    apply prod_congr rfl
    intro v _
    rw [Fintype.card_equiv (e g v),fibreSize,g.property]
  have hcard : Fintype.card (Class n h) = classSize n h := Fintype.card_subtype _
  have bound := Fintype.card_le_of_injective _ (arrangeInj (n:=n) h)
  obtain ⟨g,_,hg⟩ := mem_image.mp mem
  rw [Fintype.card_sigma,Fintype.card_equiv (arrange g h (e ⟨g,hg⟩)),Fintype.card_fin] at bound
  simp only [c,sum_const,card_univ,hcard,smul_eq_mul] at bound
  exact bound
#print axioms factorialBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
