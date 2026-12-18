import Alias29PathWord
import Alias29GuardTable
import Alias29ContactsRepair
import Alias29Batch
namespace Short2755.Primary.RootGame.Alias29.Event
open Contacts
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 12000
def width (k : Fin 3) := 16*2^k.val
theorem limits (k : Fin 3) : 0 < width k ∧ width k ≤ 64 := by fin_cases k <;> decide
def owner (k : Fin 3) (x : Ticket) : Fin (width k) :=
  ⟨x.1.1.val % width k,Nat.mod_lt _ (limits k).1⟩
def turn (x : Ticket) (j : ℕ) : Bool := decide (x.1.2.val / 2^j % 2 = 1)
def path (k : Fin 3) (x : Ticket) : Path :=
  let o : Site := ⟨(owner k x).val,lt_of_lt_of_le (owner k x).isLt ((limits k).2.trans (by decide))⟩
  let s := Nat.rec (motive := fun _ => Site) o (fun j y => step y (turn x j))
  ⟨s,turn x,fun _ => rfl⟩
def digits (x : Ticket) := Paths.ordinary (Paths.splitRanks x.2).1
def last (x : Ticket) := PhysicalRanks.word (PhysicalRanks.rankEquiv.symm (Paths.splitRanks x.2).2).1
def terminal (k : Fin 3) (x : Ticket) := endAt (path k x) (last x)
variable {H L : Type} (k : Fin 3) (a : H → Ticket) (b : L → Ticket) (x : Ticket)
def tapes : Tapes H where
  pos i := (path k (a i)).site
  dir i := turn (a i)
  follows i := (path k (a i)).follows
def valid (j : ℕ) := Valid (tapes k a) (path k x) (digits ∘ a) (digits x) j
def covered :=
  (∀ j < 44, valid k a x j ∨ (j=0 ∧ digits x 0=0)) ∧
    Guard (terminal k ∘ a) (terminal k x)

variable (h : ∀ i, ∃ l, b l = a i)
include h in
theorem joined_mono (n t : ℕ) (s : Site) :
    Joined (tapes k a) n t s → Joined (tapes k b) n t s := by
  induction n generalizing t s with
  | zero =>
    rintro ⟨i,rfl⟩
    obtain ⟨l,e⟩ := h i
    exact ⟨l,congrArg (fun z => (path k z).site t) e⟩
  | succ n ih =>
    rw [Contacts.Joined,Contacts.Joined]
    intro d r
    rcases d r with q|⟨i,u⟩
    · exact Or.inl (ih _ _ q)
    obtain ⟨l,e⟩ := h i
    right
    exact ⟨l,(congrArg (fun z => Sibling (path k z) t) e).trans u⟩

include h in
theorem monotone : covered k a x → covered k b x := by
  rintro ⟨f,⟨i,s⟩,⟨j,t⟩,u⟩
  obtain ⟨i',e⟩ := h i
  obtain ⟨j',d⟩ := h j
  refine ⟨?_,⟨i',by simp only [Function.comp_apply,e];exact s⟩,
    ⟨j',by simp only [Function.comp_apply,d];exact t⟩,?_⟩
  · intro n hn
    rcases f n hn with (v|⟨p,q,r⟩)|v
    · exact Or.inl (Or.inl (joined_mono k a b h _ _ _ v))
    · obtain ⟨p',ep⟩ := h p
      exact Or.inl (Or.inr ⟨p',(congrArg (fun z => Sibling (path k z) n) ep).trans q,
        by simp only [Function.comp_apply,ep];exact r⟩)
    · exact Or.inr v
  · rcases u with ⟨l,r⟩|u
    · obtain ⟨l',el⟩ := h l
      exact Or.inl ⟨l',by simp only [Function.comp_apply,el];exact r⟩
    right
    intro z
    obtain ⟨l,r⟩ := u z
    obtain ⟨l',el⟩ := h l
    exact ⟨l',by simp only [Function.comp_apply,el];exact r⟩

def onSet (S : Set Ticket) (y : Ticket) := covered k (fun i : S => i.val) y
theorem set_mono {S T : Set Ticket} (s : S ⊆ T) (u : onSet k S x) : onSet k T x :=
  monotone k (fun i : S => i.val) (fun i : T => i.val) x (fun i => ⟨⟨i.val,s i.property⟩,rfl⟩) u
theorem set_eq : onSet k (Set.range a) x ↔ covered k a x :=
  ⟨monotone k (fun i : Set.range a => i.val) a x (fun i => i.property),monotone k a (fun i : Set.range a => i.val) x (fun i => ⟨⟨_,i,rfl⟩,rfl⟩)⟩
def regular := (∀ j < 44, valid k a x j) ∧ Guard (terminal k ∘ a) (terminal k x)
def header :=
  (∀ i, owner k (a i) ≠ owner k x) ∧ digits x 0=0 ∧
    Joined (tapes k a) 45 1 ((path k x).site 1) ∧ Guard (terminal k ∘ a) (terminal k x)
theorem separate (hc : covered k a x) : regular k a x ∨ header k a x := by
  by_cases h0 : valid k a x 0
  · left;refine ⟨?_,hc.2⟩
    intro j hj
    rcases hc.1 j hj with h|⟨rfl,_⟩
    · exact h
    · exact h0
  have zero := ((hc.1 0 (by decide)).resolve_left h0).2
  right
  refine ⟨?_,zero,?_,hc.2⟩
  · intro i eq
    apply h0
    have eo : (tapes k a).pos i 0 = (path k x).site 0 := Fin.ext (congrArg (fun y : Fin (width k) => y.val) eq)
    by_cases e : (tapes k a).dir i 0 = (path k x).dir 0
    · right
      exact ⟨i,by rw [eo,e];rfl,zero.le.trans (Nat.zero_le _)⟩
    · left
      apply visitedJoined
      refine ⟨i,?_⟩
      rw [(tapes k a).follows,eo]
      have u : (tapes k a).dir i 0 = !(path k x).dir 0 := by
        cases r : (tapes k a).dir i 0 <;> cases s : (path k x).dir 0 <;> simp_all
      rw [u];rfl
  · exact joinedSuffix (tapes k a) (path k x) (i:=1) (a:=last ∘ a) (b:=last x)
      (u:=digits ∘ a) (v:=digits x) (by decide) hc.2
      (fun j hj hj' => (hc.1 j hj').resolve_right (by omega))
#print axioms separate
#print axioms set_eq
end
end Short2755.Primary.RootGame.Alias29.Event
