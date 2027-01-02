import Uniform2754HighSourceOrbitArtificial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Twin
open Finset Contacts Batch PriorMask.Last
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
section
variable {p : Ticket → Path} {k : Fin 3} {y : Ticket} {t : ℕ}
    (h : Seeded p (Event.path k y) t) (v : Slot)
def carrier (p : Ticket → Path) (w : Path) (t : ℕ) (v : Slot) (x : Ticket) :=
   ∃ j, t≤j ∧ j≤8 ∧ j+10≤v.t ∧ apart ((p x).site j) (w.site j) 1

include h in
theorem carrierHit (lo : 8≤v.t) (good : PriorMask.Last.target k y v) (x : Ticket)
    (away : ¬centered p (Event.path k y) x) (hit : (p x).site v.t=v.u) :
    carrier p (Event.path k y) t v x := by
  have lift (d : ℕ) (l : t≤d) (ne : (p x).site d≠(Event.path k y).site d) :
      ∃ j,t≤j ∧ j≤d ∧ apart ((p x).site j) ((Event.path k y).site j) 1 := by
    induction d,l using Nat.le_induction with
    | base => exact False.elim (ne (h.initial x))
    | succ d l ih =>
      by_cases e : (p x).site d=(Event.path k y).site d
      · refine ⟨d+1,by omega,le_rfl,?_,ne⟩
        rw [Path.follows,Path.follows,e]
        exact nearChild (samePoint _) _ _
      obtain ⟨j,z,r,q⟩ := ih e
      exact ⟨j,z,by omega,q⟩
  obtain ⟨j,z,r,a⟩ := lift 8 h.early away
  refine ⟨j,z,r,?_,a⟩
  rcases good with g|⟨w,same,c,f⟩
  · omega
  rw [←hit] at f
  rw [←same j r] at a
  by_contra! n
  exact noPair (stillNarrow a (r.trans lo) n) le_rfl c f

include h in
theorem carrierCount (lo : 8≤v.t) (hi : v.t≤44) (good : PriorMask.Last.target k y v) :
    (univ.filter fun x => ¬centered p (Event.path k y) x ∧ (p x).site v.t=v.u).card * 1024 ≤
      (univ.filter fun x => ¬centered p (Event.path k y) x).card := by
  let H := carrier p (Event.path k y) t v
  let S := univ.filter fun x => ¬centered p (Event.path k y) x ∧ (p x).site v.t=v.u
  by_cases d : t+10≤v.t
  · have r : t≤v.t-10 := by omega
    have u := pathCount p (a:=v.t-10) (n:=10) (start h r le_rfl (by omega))
      (suffixRead h r (by omega)) (by omega) (by decide) v.u H (by
        rintro x b ⟨j,l,z,e,a⟩
        refine ⟨j,l,z,e,?_⟩
        rw [start h l (by omega : j≤v.t-10) (by omega)]
        exact a)
    rw [Nat.sub_add_cancel (show 10≤v.t by omega)] at u
    have incl : S ⊆ univ.filter (fun x => H x ∧ (p x).site v.t=v.u) := by
      intro x m
      simp only [S,mem_filter,mem_univ,true_and] at m ⊢
      exact ⟨carrierHit h v lo good x m.1 m.2,m.2⟩
    have out : univ.filter H ⊆ univ.filter (fun x => ¬centered p (Event.path k y) x) := by
      intro x m
      simp only [H,mem_filter,mem_univ,true_and,carrier] at m ⊢
      obtain ⟨j,_,l,_,a⟩ := m
      exact (stillNarrow a l (by omega)).2
    exact (Nat.mul_le_mul_right _ (card_le_card incl)).trans (u.trans (card_le_card out))
  have z : S=∅ := eq_empty_iff_forall_notMem.mpr fun x m => by
    simp only [S,mem_filter,mem_univ,true_and] at m
    obtain ⟨j,l,_,u,_⟩ := carrierHit h v lo good x m.1 m.2
    omega
  change S.card*1024 ≤ _
  simp [z]
#print axioms carrierCount
end

def chance (t : ℕ) : ℚ := 1 / 2^(8-t)

private theorem rawMass {A : Type} [Fintype A] (P : A → Prop) :
    avg (fun x => Masks.ind (P x)) = ((univ.filter P).card:ℚ) / Fintype.card A := by
  simp [avg,Masks.ind]
private theorem maskMass {A : Type} [Fintype A] (P : A → Prop) [s : DecidablePred P] :
    avg (fun x => Masks.ind (P x)) = ((univ.filter P).card:ℚ) / Fintype.card A := by
  rw [Subsingleton.elim s (Classical.decPred P)]
  exact rawMass P

private theorem eitherMass {A : Type} [Fintype A] [Nonempty A] (P : A → Prop) :
    avg (fun x => Masks.ind (¬ P x)) = 1 - avg (fun x => Masks.ind (P x)) := by
  rw [eq_sub_iff_add_eq,avg,avg,←add_div,←sum_add_distrib]
  have h (x : A) : Masks.ind (¬P x) + Masks.ind (P x) = 1 := by
    by_cases e : P x <;> simp [Masks.ind,e]
  simp only [h]
  exact avgConst (A:=A) 1

variable {p : Ticket → Path} {k : Fin 3} {y : Ticket} {t : ℕ}
    (h : Seeded p (Event.path k y) t) (v : Slot)
include h
theorem centerMass : avg (fun x => Masks.ind (centered p (Event.path k y) x)) = chance t := by
  have d : (0:ℚ)<Fintype.card Ticket := by exact_mod_cast Fintype.card_pos
  rw [maskMass,chance,div_eq_div_iff d.ne' (by positivity),one_mul]
  exact_mod_cast centeredCount h

theorem otherMass : avg (fun x => Masks.ind (¬centered p (Event.path k y) x)) = 1-chance t := by
  rw [eitherMass,centerMass h]

theorem carrierMass (lo : 8≤v.t) (hi : v.t≤44) (good : PriorMask.Last.target k y v) :
    avg (fun x => Masks.ind (¬centered p (Event.path k y) x ∧ (p x).site v.t=v.u)) ≤
    (1-chance t) * (2/2048) := by
  rw [←otherMass h,maskMass,maskMass,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [show (2:ℚ)/2048=1/1024 by norm_num,←mul_div_assoc,mul_one,le_div_iff₀ (by norm_num)]
  have cast (a b : ℕ) (e : a*1024≤b) : (a:ℚ)*1024≤(b:ℚ) := by exact_mod_cast e
  exact cast _ _ (carrierCount h v lo hi good)
#print axioms carrierMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Twin
