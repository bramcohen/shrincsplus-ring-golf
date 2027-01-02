import Uniform2754HighSourceOrbitForce
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Twin
noncomputable section
set_option linter.constructorNameAsVariable false
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
section
section
open Finset Contacts Batch Deck
open _root_.Alias29.Digest (Ticket)
open scoped Classical
structure Seeded (p : Ticket → Path) (w : Path) (t : ℕ) : Prop where
  early : t ≤ 8
  initial : ∀ x,(p x).site t=w.site t
  later : ∀ x j,t ≤ j → j<46 → (p x).dir j=Event.turn x j
variable {p : Ticket → Path} {w : Path} {t : ℕ} (h : Seeded p w t)
def centered (p : Ticket → Path) (w : Path) (x : Ticket) := (p x).site 8=w.site 8

include h in
theorem suffixRead {a n : ℕ} (lo : t≤a) (hi : a+n≤46) (x : Ticket) :
    read (p x) a n=read (Event.path 0 x) a n := by
  funext i
  exact h.later x _ (by omega : t≤a+i.val) (by omega)

include h in
theorem start {a u n : ℕ} (lo : t≤u) (hi : u≤a) (upper : a≤46) (x : Ticket) (b : Bits n) :
    (p (Wide.replace x a b)).site u=(p x).site u := by
  induction u,lo using Nat.le_induction with
  | base => rw [h.initial,h.initial]
  | succ u l ih =>
    rw [Path.follows,Path.follows,ih (by omega),h.later _ u l (by omega),
      h.later x u l (by omega),Wide.before x a b (by omega : u<a) (by omega)]

include h in
theorem centeredCount :
    (univ.filter (centered p w)).card * 2^(8-t)=Fintype.card Ticket := by
  have le := h.early
  have stop : t+(8-t)=8 := Nat.add_sub_of_le le
  have hi : t+(8-t)≤46 := by omega
  have up := pathCount p (a:=t) (n:=8-t) (start h le_rfl le_rfl (by omega))
    (suffixRead h le_rfl hi) hi (by omega) (w.site 8) (fun _ => True)
    (fun _ _ _ => trivial)
  rw [stop] at up
  simp only [true_and,filter_true,card_univ] at up
  have eq : univ.filter (centered p w) = univ.filter (fun x => (p x).site 8=w.site 8) := by
    ext x
    simp only [mem_filter,centered]
  rw [eq]
  refine le_antisymm ?_ ?_
  · exact up
  let u := read w t (8-t)
  rw [←bitCount (8-t),←card_univ (α:=Bits (8-t)),←card_product,←card_univ (α:=Ticket)]
  apply card_le_card_of_injOn (fun z => (Wide.replace z t u,read (Event.path 0 z) t (8-t)))
  · intro z _
    simp only [mem_coe,mem_product,mem_filter,mem_univ,true_and,and_true]
    apply Fin.ext
    have matchSite : ((p (Wide.replace z t u)).site (t+(8-t))).val = (w.site (t+(8-t))).val := by
      rw [position,position,h.initial,suffixRead h le_rfl hi,Wide.extract _ z t u hi]
    rw [stop] at matchSite
    exact matchSite
  intro x _ y _ e
  obtain ⟨r,b⟩ := Prod.mk.inj e
  apply Wide.draw.injective
  have q := congrArg Wide.draw r
  simp only [Wide.replace,Equiv.apply_symm_apply,Prod.mk.injEq] at q
  refine Prod.ext q.1 (Prod.ext ?_ q.2.2)
  funext j
  by_cases z : t≤j.val ∧ j.val<t+(8-t)
  · have c := congrFun b ⟨j.val-t,by omega⟩
    simp only [read,Nat.add_sub_of_le z.1] at c
    exact c
  simpa only [dif_neg z] using congrFun q.2.1 j

theorem realSeed (k : Fin 3) (y : Ticket) (i : Fin 46) (early : i.val<8) (cut : ℕ) :
    Seeded (fun x => Event.path k (refillTail i cut y x)) (Event.path k y) (i.val+1) := by
  refine ⟨early,?_,?_⟩
  · intro x
    rw [Path.follows,Path.follows,knownSite k (preservedTail i cut y x) i.val le_rfl]
    exact congrArg _ (edge i cut y x)
  intro x j l u
  exact (forcedTail i cut y x).1 ⟨j,u⟩ l
#print axioms centeredCount
#print axioms realSeed
end

open Finset Contacts Batch PriorMask.Last
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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

open Finset Contacts Batch PriorMask.Last
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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
