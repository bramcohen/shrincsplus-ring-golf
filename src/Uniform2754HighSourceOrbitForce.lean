import Uniform2754HighSourceOrbitTwin
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Twin
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000
section
open Finset Contacts Batch Deck
open _root_.Alias29.Digest (Ticket)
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
#print axioms paired
#print axioms pinMatch
end

open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Wide
set_option linter.constructorNameAsVariable false in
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
#print axioms pathCount
#print axioms forceUpper
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.Twin
