import Uniform2754HighSourceOrbitPay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Rolling
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option linter.constructorNameAsVariable false

def wholeGrant : Joint.Grant := ⟨1,0,0,0⟩
theorem wholeOK : wholeGrant.ok := by norm_num [wholeGrant,Joint.Grant.ok]

def widthRoles (a : ℕ) (e : Weights) := a+e.1+e.2.1
def laterRoles (d : ℕ) (e : Weights) := d+e.2.2
abbrev bins (H c a d : ℕ) (e : Weights) :=
    ↥(sectionOf H c (widthRoles a e) (laterRoles d e))
abbrev places (d : ℕ) (e : Weights) (x : ℕ × ℕ) :=
  (Fin e.1 ↪ Fin x.1) × (Fin e.2.1 ↪ Fin x.2) × (Fin e.2.2 ↪ Fin (laterRoles d e))
abbrev Posting (H c a d : ℕ) (e : Weights) :=
  Σ x : bins H c a d e,places d e x.val

variable (H c a d : ℕ) (e : Weights)
def landing (u : Posting H c a d e) : Census :=
    ⟨c,widthRoles a e-u.1.val.1-u.1.val.2,u.1.val.1,u.1.val.2,laterRoles d e⟩

theorem placesCount (x : ℕ × ℕ) :
    Fintype.card (places d e x)=Joint.factor x.1 x.2 e.1 e.2.1 * (laterRoles d e).descFactorial e.2.2 := by
  simp only [places,Fintype.card_prod,Fintype.card_embedding_eq,Fintype.card_fin,
    Joint.factor,mul_assoc]

theorem landingTotal (L : List Rolling.Step) :
    shifted (dualGrid L H c) wholeGrant a d e =
      ∑ u : Posting H c a d e,Rolling.run L seed35 (landing H c a d e u) := by
  simp only [shifted,Joint.term,wholeGrant,one_mul,zero_mul,add_zero,dualGrid,projection]
  rw [sum_mul,Fintype.sum_sigma]
  change (∑ z ∈ sectionOf H c (widthRoles a e) (laterRoles d e), _ ) = _
  rw [←sum_attach]
  apply sum_congr rfl
  intro z _
  dsimp only [landing]
  rw [sum_const,card_univ,placesCount,nsmul_eq_mul,Nat.cast_mul]
  unfold widthRoles laterRoles
  ring

theorem landingLoad (u : Posting H c a d e) : (landing H c a d e u).load ≤ H := by
  have q := (mem_filter.mp u.1.property).2
  simp only [landing,Census.load]
  omega
#print axioms landingTotal
#print axioms landingLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
