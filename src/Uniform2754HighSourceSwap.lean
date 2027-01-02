import Uniform2754HighSourceDirections
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
open Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 2100000
section
section
abbrev Data := Fin 64 × Bits 46 × Vector11 × Fin 255
def deal : Ticket ≃ Data :=
  Wide.draw.trans (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) splitRanks))

def append (t : Fin 46) (cut : ℕ) (a b : Data) : Data :=
  (a.1,(fun j => if t<j then b.2.1 j else a.2.1 j),
    (fun j => if cut ≤ j.val then b.2.2.1 j else a.2.2.1 j),b.2.2.2)

def exchange (t : Fin 46) (cut : ℕ) (out : Bool) (z : Data × Data) :=
  if z.1.2.1 t=out then
    (append t cut z.1 z.2,append t cut z.2 z.1)
  else z

theorem back (t : Fin 46) (cut : ℕ) (a b : Data) :
    append t cut (append t cut a b) (append t cut b a)=a := by
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl))
  · funext j
    simp only [append]
    split <;> rfl
  funext j
  simp only [append]
  split <;> rfl

theorem exchangeTwice (t : Fin 46) (cut : ℕ) (out : Bool) :
    Function.Involutive (exchange t cut out) := by
  rintro ⟨a,b⟩
  by_cases h : a.2.1 t=out
  · have e : (append t cut a b).2.1 t=out := by simp [append,h]
    simp only [exchange,h,if_true,e,back]
  simp [exchange,h]

def complement (t : Fin 46) (a : Data) : Data :=
  (a.1,(fun j => if j=t then !a.2.1 j else a.2.1 j),a.2.2)
theorem flipTwice (t : Fin 46) : Function.Involutive (complement t) := by
  intro a
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext j
  by_cases e : j=t <;> simp [complement,e]

def rearrange (t : Fin 46) (cut : ℕ) (out : Bool) : Equiv.Perm (Data × Data) :=
  (exchangeTwice t cut out).toPerm.trans
    (Equiv.prodCongr (flipTwice t).toPerm (Equiv.refl _))

def couple (t : Fin 46) (cut : ℕ) (out : Bool) : Equiv.Perm (Ticket × Ticket) :=
  (Equiv.prodCongr deal deal).trans ((rearrange t cut out).trans (Equiv.prodCongr deal deal).symm)

theorem coupledData (t : Fin 46) (cut : ℕ) (out : Bool) (a b : Ticket) :
    (deal (couple t cut out (a,b)).1,deal (couple t cut out (a,b)).2) =
      rearrange t cut out (deal a,deal b) := by
  exact (Equiv.prodCongr deal deal).apply_symm_apply _
#print axioms coupledData
end

variable (t : Fin 46) (cut : ℕ) (out : Bool) (a b : Ticket)
theorem outward (e : Event.turn a t.val=out) :
    deal (couple t cut out (a,b)).1 = complement t (append t cut (deal a) (deal b)) ∧
    deal (couple t cut out (a,b)).2 = append t cut (deal b) (deal a) := by
  have q := coupledData t cut out a b
  change (deal a).2.1 t=out at e
  change _ = (complement t (exchange t cut out (deal a,deal b)).1,
    (exchange t cut out (deal a,deal b)).2) at q
  simpa only [exchange,e,if_true,Prod.mk.injEq] using q

theorem inward (e : Event.turn a t.val≠out) :
    deal (couple t cut out (a,b)).1 = complement t (deal a) ∧
    deal (couple t cut out (a,b)).2 = deal b := by
  have q := coupledData t cut out a b
  change (deal a).2.1 t≠out at e
  change _ = (complement t (exchange t cut out (deal a,deal b)).1,
    (exchange t cut out (deal a,deal b)).2) at q
  simpa only [exchange,e,if_false,Prod.mk.injEq] using q

def known (t : Fin 46) (cut : ℕ) (a b : Ticket) :=
  (deal a).1=(deal b).1 ∧
  (∀ j : Fin 46, j<t → (deal a).2.1 j=(deal b).2.1 j) ∧
  (∀ j : Fin 11, j.val<cut → (deal a).2.2.1 j=(deal b).2.2.1 j)

theorem preserve : known t cut (couple t cut out (a,b)).1 a := by
  unfold known
  by_cases e : Event.turn a t.val=out
  · rw [(outward t cut out a b e).1]
    exact ⟨rfl,fun j h => by simp [complement,append,h.ne,not_lt_of_ge h.le],
      fun j h => by simp [complement,append,not_le_of_gt h]⟩
  rw [(inward t cut out a b e).1]
  exact ⟨rfl,fun j h => by simp [complement,h.ne],fun _ _ => rfl⟩

theorem edgeFlip : Event.turn (couple t cut out (a,b)).1 t.val= !(Event.turn a t.val) := by
  change (deal _).2.1 t= !(Event.turn a t.val)
  by_cases e : Event.turn a t.val=out
  · rw [(outward t cut out a b e).1]
    simp only [complement,append,lt_self_iff_false,if_false,if_true]
    rfl
  rw [(inward t cut out a b e).1]
  exact if_pos rfl

def holds (t : Fin 46) (cut : ℕ) (a b : Ticket) :=
  (∀ j : Fin 46, t<j → (deal a).2.1 j=(deal b).2.1 j) ∧
  (∀ j : Fin 11, cut≤j.val → (deal a).2.2.1 j=(deal b).2.2.1 j) ∧
  (deal a).2.2.2=(deal b).2.2.2

theorem future :
    if Event.turn a t.val=out then
      holds t cut (couple t cut out (a,b)).2 a ∧ holds t cut (couple t cut out (a,b)).1 b
    else holds t cut (couple t cut out (a,b)).1 a ∧ holds t cut (couple t cut out (a,b)).2 b := by
  unfold holds
  split
  next e =>
    obtain ⟨u,v⟩ := outward t cut out a b e
    rw [u,v]
    exact ⟨⟨fun j h => by simp [append,h],fun j h => by simp [append,h],rfl⟩,
      fun j h => by simp [complement,append,h,h.ne'],fun j h => by simp [complement,append,h],rfl⟩
  next e =>
    obtain ⟨u,v⟩ := inward t cut out a b e
    rw [u,v]
    exact ⟨⟨fun j h => by simp [complement,h.ne'],fun _ _ => rfl,rfl⟩,fun _ _ => rfl,fun _ _ => rfl,rfl⟩
#print axioms future
end

variable (t : Fin 46) (cut : ℕ) (out : Bool)

def bridge (a y z : Ticket) :=
  known t cut y a ∧ Event.turn y t.val= !(Event.turn a t.val) ∧
  (if Event.turn a t.val=out then holds t cut z a else holds t cut y a)

theorem swapLaw (a b : Ticket) :
    bridge t cut out a (couple t cut out (a,b)).1 (couple t cut out (a,b)).2 := by
  have u := future t cut out a b
  refine ⟨preserve t cut out a b,edgeFlip t cut out a b,?_⟩
  split <;> split at u <;> first | exact u.1 | contradiction

theorem liftEvent (A : Ticket → Prop) :
    probability A = probability (fun z : Ticket × Ticket => A z.1) := by
  unfold probability avg
  conv_rhs => rw [Fintype.sum_prod_type,Fintype.card_prod]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum,Nat.cast_mul]
  have pos : (Fintype.card Ticket : ℚ) ≠ 0 := by positivity
  field_simp

theorem paySwap (A : Ticket → Prop) (B : Ticket × Ticket → Prop)
    (transfer : ∀ a y z, A a → bridge t cut out a y z → B (y,z)) :
    probability A ≤ probability B := by
  have eq : probability B = probability (fun z => B (couple t cut out z)) := by
    unfold probability avg
    rw [←Equiv.sum_comp (couple t cut out)]
  rw [liftEvent,eq]
  exact probMono (fun z h => transfer z.1 _ _ h (swapLaw t cut out z.1 z.2))

theorem keepDigit {a y z : Ticket} (q : bridge t cut out a y z) (j : ℕ) (lt : j/4<cut) :
    Event.digits y j=Event.digits a j := by
  unfold Event.digits Paths.ordinary
  split
  next u =>
    have w : (splitRanks y.2).1 ⟨j/4,u⟩=(splitRanks a.2).1 ⟨j/4,u⟩ :=
      q.1.2.2 ⟨j/4,u⟩ lt
    rw [w]
  rfl

theorem copyDigit {a y : Ticket} (q : holds t cut y a) (j : ℕ) (le : cut≤j/4) :
    Event.digits y j=Event.digits a j := by
  unfold Event.digits Paths.ordinary
  split
  next u =>
    have w : (splitRanks y.2).1 ⟨j/4,u⟩=(splitRanks a.2).1 ⟨j/4,u⟩ :=
      q.2.1 ⟨j/4,u⟩ le
    rw [w]
  rfl
#print axioms paySwap
#print axioms copyDigit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Deck
