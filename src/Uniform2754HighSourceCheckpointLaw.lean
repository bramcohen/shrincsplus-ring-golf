import Uniform2754HighSourceOwnership
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Debt
noncomputable section
set_option maxHeartbeats 2400000
section
open Contacts Batch Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
variable {H : Type} (p : Tapes H) (w : Path) (u : H → ℕ → ℕ) (v : ℕ → ℕ)

def paid (t : ℕ) (Q : Finset Site) := ∀ x ∈ Q, Contacts.Joined p (46-t) t x

def push (t : ℕ) (Q : Finset Site) : Finset Site :=
  univ.filter (fun y => (∃ x ∈ Q, ∃ b, step x b=y) ∧ ¬Sent p t y)

theorem push_iff {t : ℕ} (ht : t<46) (Q : Finset Site) :
    paid p t Q ↔ paid p (t+1) (push p t Q) := by
  unfold paid
  rw [show 46-t=46-(t+1)+1 by omega]
  constructor
  · intro h y m
    obtain ⟨_,⟨x,hx,b,rfl⟩,absent⟩ := mem_filter.mp m
    have a := h x hx
    rw [Contacts.Joined] at a
    exact (a b).resolve_right absent
  · intro h x hx
    rw [Contacts.Joined]
    intro b
    by_cases a : Sent p t (step x b)
    · exact Or.inr a
    exact Or.inl (h _ (mem_filter.mpr ⟨mem_univ _,⟨x,hx,b,rfl⟩,a⟩))

def advance (t : ℕ) (Q : Finset Site) : Finset Site :=
  insert (Sibling w t) (push p t Q) |>.filter (fun y =>
    (y ∈ push p t Q ∨ ¬GoodSend p w u v t) ∧ ¬Visited p (t+1) y ∧ y ≠ w.site (t+1))

theorem advance_iff {t : ℕ} (ht : t<44)
    (target : Contacts.Joined p (46-(t+1)) (t+1) (w.site (t+1))) (Q : Finset Site) :
    paid p t Q ∧ Valid p w u v t ↔ paid p (t+1) (advance p w u v t Q) := by
  rw [push_iff p (by omega : t<46)]
  unfold Valid
  rw [show 45-t=46-(t+1) by omega]
  constructor
  · rintro ⟨h,g⟩ y m
    obtain ⟨d,e,_⟩ := mem_filter.mp m
    rcases mem_insert.mp d with rfl | f
    · rcases e with f | f
      · exact h _ f
      exact g.resolve_right f
    exact h _ f
  · intro h
    have rest (y : Site) (m : y ∈ insert (Sibling w t) (push p t Q))
        (f : y ∈ push p t Q ∨ ¬GoodSend p w u v t) :
        Contacts.Joined p (46-(t+1)) (t+1) y := by
      by_cases a : Visited p (t+1) y
      · exact visitedJoined p y _ _ a
      by_cases b : y = w.site (t+1)
      · exact b.symm ▸ target
      exact h y (mem_filter.mpr ⟨m,f,a,b⟩)
    refine ⟨fun y m => rest y (mem_insert_of_mem m) (.inl m),?_⟩
    by_cases g : GoodSend p w u v t
    · exact .inr g
    exact .inl (rest _ (mem_insert_self _ _) (.inr g))

#print axioms advance_iff
end

section
open Contacts Batch Finset
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n : ℕ} (k : Fin 3) (b : Bucket n) (x : Ticket) (i : ℕ)

def state : ℕ → Finset Site
  | 0 => ∅
  | t+1 => if i<t then
      advance (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) t (state t)
    else ∅

theorem empty {t : ℕ} (a : t ≤ i+1) : state k b x i t=∅ := by
  cases t with
  | zero => rfl
  | succ j => rw [state,if_neg (by omega)]

def rest (t : ℕ) := (∀ d, i<d → t≤d → d<44 → Event.valid k b x d) ∧
   Guard (Event.terminal k ∘ b) (Event.terminal k x)

theorem shift {t : ℕ} (a : t<44) :
    paid (Event.tapes k b) t (state k b x i t) ∧ rest k b x i t ↔
    paid (Event.tapes k b) (t+1) (state k b x i (t+1)) ∧ rest k b x i (t+1) := by
  rw [state]
  by_cases s : i<t
  · rw [if_pos s]
    have m (r : rest k b x i (t+1)) :=
      advance_iff (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) a
        (joinedSuffix (Event.tapes k b) (Event.path k x)
          (a:=Event.last ∘ b) (b:=Event.last x) (u:=Event.digits ∘ b) (v:=Event.digits x)
          (i:=t+1) (by omega) r.2 (fun d l u => r.1 d (by omega) l u)) (state k b x i t)
    constructor
    · rintro ⟨h,r⟩
      have e : rest k b x i (t+1) := ⟨fun d l j u => r.1 d l (by omega) u,r.2⟩
      exact ⟨(m e).mp ⟨h,r.1 t s le_rfl a⟩,e⟩
    · rintro ⟨h,r⟩
      obtain ⟨e,f⟩ := (m r).mpr h
      refine ⟨e,?_,r.2⟩
      intro d l j u
      by_cases q : d=t
      · subst d;exact f
      exact r.1 d l (by omega) u
  · rw [if_neg s,empty k b x i (by omega : t ≤ i+1)]
    simp only [paid,notMem_empty,false_implies,forall_const,true_and]
    unfold rest
    exact and_congr_left fun _ => ⟨fun h d l j u => h d l (by omega) u,
      fun h d l j u => h d l (by omega) u⟩

theorem splitAt (t : ℕ) (a : t≤44) : suffix k n x i b ↔
    paid (Event.tapes k b) t (state k b x i t) ∧ rest k b x i t := by
  induction t with
  | zero => simp [state,paid,rest,suffix]
  | succ t ih => exact (ih (by omega)).trans (shift k b x i (by omega))

theorem lastTen (s : i<36) : suffix k n x i b ↔
    (∀ y ∈ state k b x i 36, Contacts.Joined (Event.tapes k b) 10 36 y) ∧
    (∀ d, 36≤d → d<44 → Event.valid k b x d) ∧
      Guard (Event.terminal k ∘ b) (Event.terminal k x) := by
  rw [splitAt k b x i 36 (by decide)]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun h d l u => h d (by omega) l u, fun h d _ l u => h d l u⟩
#print axioms lastTen
end

open Contacts Batch Finset Deck
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
variable {n : ℕ} (k : Fin 3) {a b : Bucket n} {x y : Ticket} (i : ℕ)

theorem digit {z w : Ticket} (h : known 36 9 z w) (d : ℕ) (hd : d<36) :
    Event.digits z d=Event.digits w d := by
  unfold Event.digits Paths.ordinary
  split
  next u =>
    have e : (Paths.splitRanks z.2).1 ⟨d/4,u⟩=(Paths.splitRanks w.2).1 ⟨d/4,u⟩ :=
      h.2.2 ⟨d/4,u⟩ (show d/4<9 by omega)
    rw [e]
  rfl

theorem sameAdvance (h : ∀ f, known 36 9 (a f) (b f)) (g : known 36 9 x y)
    (t : ℕ) (ht : t<36) (Q : Finset Site) :
    advance (Event.tapes k a) (Event.path k x) (Event.digits ∘ a) (Event.digits x) t Q =
    advance (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) t Q := by
  have e : ∀ f, Sibling (Event.path k (a f)) t=Sibling (Event.path k (b f)) t :=
    fun f => knownSibling k (h f) t ht
  have v : ∀ z, Visited (Event.tapes k a) (t+1) z=Visited (Event.tapes k b) (t+1) z := by
    intro z
    change (∃ f, (Event.path k (a f)).site (t+1)=z)=(∃ f, (Event.path k (b f)).site (t+1)=z)
    simp only [fun f => knownSite k (h f) (t+1) ht]
  have s : ∀ z, Sent (Event.tapes k a) t z=Sent (Event.tapes k b) t z := by
    intro z
    change (∃ f, Sibling (Event.path k (a f)) t=z)=(∃ f, Sibling (Event.path k (b f)) t=z)
    simp only [e]
  have r : GoodSend (Event.tapes k a) (Event.path k x) (Event.digits ∘ a) (Event.digits x) t =
      GoodSend (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) t := by
    change (∃ f, Sibling (Event.path k (a f)) t=Sibling (Event.path k x) t ∧
      Event.digits x t≤Event.digits (a f) t)=(∃ f, Sibling (Event.path k (b f)) t=
        Sibling (Event.path k y) t ∧ Event.digits y t≤Event.digits (b f) t)
    simp only [e,knownSibling k g t ht,digit g t ht,fun f => digit (h f) t ht]
  ext z
  simp only [advance,push,mem_filter,mem_insert,s,v,r,knownSibling k g t ht,knownSite k g (t+1) ht]

theorem determined (h : ∀ f, known 36 9 (a f) (b f)) (g : known 36 9 x y) :
    state k a x i 36=state k b y i 36 := by
  suffices ∀ t, t≤36 → state k a x i t=state k b y i t from this _ le_rfl
  intro t ht
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [state,state,ih (by omega),sameAdvance k h g t ht]
#print axioms determined
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Debt
