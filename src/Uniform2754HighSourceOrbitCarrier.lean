import Uniform2754HighSourceOrbitTwin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Twin
open Finset Contacts Batch PriorMask.Last
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000
set_option linter.constructorNameAsVariable false

section
open Finset Contacts Batch Deck
set_option maxHeartbeats 1700000
section
open Finset Contacts Batch
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Wide
set_option maxHeartbeats 2500000
set_option linter.constructorNameAsVariable false in
section
open Finset Contacts Batch Deck
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable (t : Fin 46) (x z : Ticket)

def pin (v : Bool) : Ticket :=
  if Event.turn z t.val = (if v then Event.turn x t.val else !(Event.turn x t.val))
  then z else invert t z

theorem pinTurn (v : Bool) :
    Event.turn (pin t x z v) t.val = if v then Event.turn x t.val else !(Event.turn x t.val) := by
  cases v <;> simp only [pin,if_true,Bool.false_eq_true,if_false] <;>
    cases a : Event.turn z t.val <;> cases b : Event.turn x t.val <;> simp [invertTime,a,b]
theorem pinMatch (v : Bool) (cut : ℕ) :
    Event.turn (pin t x z v) t.val=Event.turn (virtualTicket t cut x z v) t.val ∧
    holds t cut (virtualTicket t cut x z v) (pin t x z v) := by
  constructor
  · rw [pinTurn]
    cases v <;> simp [virtualTicket,edge,invertTime]
  have u := independent t cut x z v
  unfold pin
  generalize (if v then Event.turn x t.val else !(Event.turn x t.val))=r
  split
  · exact u
  have e := invertHolds t cut z
  exact ⟨fun j h => (u.1 j h).trans (e.1 j h).symm,
    fun j h => (u.2.1 j h).trans (e.2.1 j h).symm,u.2.2.trans e.2.2.symm⟩

theorem both (f : Ticket → ℚ) :
    avg (fun a => f (pin t x a false)) + avg (fun a => f (pin t x a true))=avg f+avg f := by
  let e := Function.Involutive.toPerm (invert t) (invertTwice t)
  have s : avg (fun a => f (invert t a)) = avg f := sameAvg e f
  have h : (fun a => f (pin t x a false)+f (pin t x a true)) =
      (fun a => f (invert t a)+f a) := by
    funext a
    unfold pin
    cases Event.turn a t.val <;> cases Event.turn x t.val <;> simp [add_comm]
  rw [←avgPlus,h,avgPlus,s]

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hi : i<44) (y : Ticket) (u : Joint.Query)
    (C : Programs (firstFrame k y i) k (i+1) u) (A : Ticket → Demands u C n)

def bookedSide (v : Bool) (r : Ticket) : Demands u C n :=
  fun a d s e g j b => A (pin (clock s i hi) x r v) a d s e g j b

theorem paired :
    combine k i y u C (blend k i y u C A) (blend k i y u C A) =
    combine k i y u C (blend k i y u C (bookedSide x k i hi y u C A false))
      (blend k i y u C (bookedSide x k i hi y u C A true)) := by
  funext a d s e g j b
  exact (both (clock s i hi) x (fun r => A r a d s e g j b)).symm
end

theorem pathCount (p : Ticket → Path) {a n : ℕ}
    (kept : ∀ x b,(p (replace x a (b : Bits n))).site a=(p x).site a)
    (sameDir : ∀ x,read (p x) a n=read (Event.path 0 x) a n) (hi : a+n≤46) (bound : n≤11)
    (s : Site) (H : Ticket → Prop) (stable : ∀ x (b : Bits n), H x → H (replace x a b)) :
    (univ.filter (fun x => H x ∧ (p x).site (a+n)=s)).card * 2^n ≤
      (univ.filter H).card := by
  rw [←bitCount n,←card_univ,←card_product]
  apply card_le_card_of_injOn (fun z => replace z.1 a z.2)
  · intro z hz
    simp only [mem_coe,mem_filter,mem_product,mem_univ,true_and,and_true] at hz ⊢
    exact stable _ _ hz.1
  intro x hx y hy e
  change replace x.1 a x.2=replace y.1 a y.2 at e
  simp only [mem_coe,mem_filter,mem_product,mem_univ,true_and,and_true] at hx hy
  have same : (p x.1).site a=(p y.1).site a := by
    rw [←kept x.1 x.2,←kept y.1 y.2,e]
  have endEq : (p x.1).site (a+n)=(p y.1).site (a+n) :=
    hx.2.trans hy.2.symm
  have sameBits : read (p x.1) a n = read (p y.1) a n := by
    apply faithful
    have m := congrArg Fin.val endEq
    rw [position,position,same] at m
    have h := small n (read (p x.1) a n)
    have g := small n (read (p y.1) a n)
    have z := Nat.pow_le_pow_right (by decide : 0<2) bound
    norm_num at z
    omega
  rw [sameDir,sameDir] at sameBits
  refine Prod.ext (Wide.draw.injective ?_) ?_
  · have q := congrArg Wide.draw e
    simp only [replace,Equiv.apply_symm_apply,Prod.mk.injEq] at q
    refine Prod.ext q.1 (Prod.ext ?_ q.2.2)
    funext i
    by_cases p : a ≤ i.val ∧ i.val<a+n
    · have t := congrFun sameBits ⟨i.val-a,by omega⟩
      simp only [read,Nat.add_sub_of_le p.1] at t
      exact t
    simpa only [dif_neg p] using congrFun q.2.1 i
  rw [←extract 0 x.1 a x.2 hi,←extract 0 y.1 a y.2 hi,e]

variable (t : Fin 46) (x : Ticket)
def force (out : Bool) (z : Ticket) := if Event.turn z t.val=out then z else invert t z

theorem forceMean (out : Bool) (f : Ticket → ℚ) :
    avg (fun z => f (force t out z)) =
      2 * avg (fun z => Masks.ind (Event.turn z t.val=out)*f z) := by
  let g := fun z => Masks.ind (Event.turn z t.val=out)*f z
  have u : (fun z => f (force t out z)) = (fun z => g z+g (invert t z)) := by
    funext z
    unfold g force
    cases out <;> cases h : Event.turn z t.val <;> simp [Masks.ind,invertTime,h]
  let e := Function.Involutive.toPerm (invert t) (invertTwice t)
  have s : avg (fun z => g (invert t z))=avg g := sameAvg e g
  rw [u,avgPlus,s,two_mul]

theorem forceUpper (out : Bool) (f : Ticket → ℚ) (nn : ∀ z,0≤f z) :
    avg (fun z => f (force t out z)) ≤ 2 * avg f := by
  rw [forceMean]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply avgMono
  intro z
  unfold Masks.ind
  split <;> simp [nn]
end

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
end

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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Twin
