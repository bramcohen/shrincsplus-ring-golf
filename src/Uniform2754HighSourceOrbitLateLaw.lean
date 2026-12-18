import Uniform2754HighSourceOrbitSupply
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Twin
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 19000
set_option linter.constructorNameAsVariable false
def LateLaw (p : Ticket → Path) (H : Ticket → Prop) :=
    ∀ v : Slot,19≤v.t → v.t≤44 →
    (∑ x,Masks.ind (H x ∧ (p x).site v.t=v.u)) ≤ (1/2048:ℚ)*∑ x,Masks.ind (H x)
def holdsAfter (H : Ticket → Prop) :=
    ∀ x a (b : Bits 11),8≤a → a+11≤44 → H x → H (Wide.replace x a b)

private theorem normCount {A : Type} [Fintype A] (P : A → Prop) [s : DecidablePred P] :
    (∑ x,Masks.ind (P x)) = ((univ.filter P).card:ℚ) := by
  have raw (Q : A → Prop) : (∑ x,Masks.ind (Q x)) = ((univ.filter Q).card:ℚ) := by
    simp [Masks.ind]
  rw [Subsingleton.elim s (Classical.decPred P)]
  exact raw P

theorem latePath (p : Ticket → Path) (H : Ticket → Prop) (ok : holdsAfter H)
    (unchanged : ∀ a,8≤a → a+11≤44 → ∀ x (b : Bits 11),(p (Wide.replace x a b)).site a=(p x).site a)
    (free : ∀ a,8≤a → a+11≤44 → ∀ x, read (p x) a 11=read (Event.path 0 x) a 11) :
    LateLaw p H := by
  intro v lo hi
  have l : 8≤v.t-11 := by omega
  have d : v.t-11+11=v.t := Nat.sub_add_cancel (by omega)
  have z : v.t-11+11≤44 := by omega
  have e := pathCount p (unchanged _ l z) (free _ l z) (by omega) le_rfl v.u H
    (fun x b => ok x _ b l z)
  rw [d] at e
  have cast (a b : ℕ) (m : a*2^11≤b) : (a:ℚ) ≤ (1/2048:ℚ)*b := by
    have q : (a:ℚ)*2^11≤b := by exact_mod_cast m
    linarith
  rw [normCount,normCount]
  exact cast _ _ e

theorem lateOrdinary (k : Fin 3) (i : ℕ) (y : Ticket) (early : i<8) (key : Key i) :
    LateLaw (Event.path k) (fun x => signature k i y x=key ∧ ¬survivor k y x) := by
  apply latePath
  · rintro x a b lo hi ⟨p,q⟩
    refine ⟨Eq.trans ?_ p,?_⟩
    · funext t
      have u : t.val<8 := by omega
      have s := beforeSibling k x (z:=a) b u (by omega : t.val<a)
      have d : Event.digits (Wide.replace x a b)=Event.digits x := by unfold Event.digits;rw [Wide.ranks]
      have v : (Event.path k (Wide.replace x a b)).site (t.val+1)=(Event.path k x).site (t.val+1) :=
        Wide.start _ _ _ _ (by omega) (by omega)
      unfold signature PriorMask.signature
      split
      next e => simp only [Prod.mk.injEq,decide_eq_decide];simpa [←e,send,v,s,d]
      simp only [Prod.mk.injEq,decide_eq_decide];simp [childHit,send,v,s,d]
    unfold survivor
    rw [Wide.start k x a b lo (by decide)]
    exact q
  · intro a _ hi x b
    exact Wide.start k x a b le_rfl (by omega)
  intro a _ _ x
  rfl

theorem lateArtificial {p : Ticket → Path} {w : Path} {t : ℕ} (h : Seeded p w t) :
    LateLaw p (fun x => ¬Twin.centered p w x) := by
  have u := h.early
  apply latePath
  · intro x a b lo hi
    simp only [Twin.centered]
    rw [Twin.start h u lo (by omega)]
    exact id
  · intro a l z
    exact Twin.start h (by omega) le_rfl (by omega)
  intro a l z
  exact suffixRead h (by omega) (by omega)
#print axioms lateOrdinary
#print axioms lateArtificial
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
