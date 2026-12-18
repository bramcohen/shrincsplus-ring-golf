import Alias29ContactsEvents
import Alias29Profiles
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths
set_option maxHeartbeats 700000
set_option maxRecDepth 6000

inductive Run where
  | dark
  | initial (j : ℕ)
  | joins (i j : ℕ)
  | visit (i : ℕ)
  | send (i : ℕ)
deriving DecidableEq, Repr

namespace Run
def valid : Run → Prop
  | dark => True
  | initial j => j ≤ 4
  | joins i j => i < j ∧ j ≤ 4
  | visit i | send i => i < 4

def atSlot : Run → ℕ → Event
  | dark, _ => .silent
  | initial j, n => if n < j then .follow else if n=j then .depart else .silent
  | joins i j, n => if n < i then .silent else if n=i then .enter else
      if n < j then .follow else if n=j then .depart else .silent
  | visit i, n => if n=i then .visit else .silent
  | send i, n => if n=i then .send else .silent

def streak (i j : ℕ) : Atom :=
  if j=4 then ⟨i,4,4,2^i,1⟩ else ⟨i,j,j,2^(3-j+i),0⟩

def atom (boost : ℕ) : Run → Atom
  | dark => ⟨0,0,4,16,0⟩
  | initial j => streak 0 j
  | joins i j => streak (i+1) j
  | visit i => ⟨0,0,i,16,0⟩
  | send i => ⟨i,i+1,4,16*boost,0⟩
end Run

variable (a w : Path) (s : ℕ)
def slot (n : ℕ) := event a w (s+n)
theorem sameCenter (n : ℕ) : (slot a w s n).central=true ↔ a.site (s+n)=w.site (s+n) :=
  startEq .. 
theorem carry (n : ℕ) : (slot a w s n).live = (slot a w s (n+1)).central :=
  eventCarry .. 

theorem quiet (i j : ℕ) (ne : (slot a w s i).central=false)
    (h : ∀ n, i ≤ n → n < j → (slot a w s n).arrival=false) :
    ∀ n, i ≤ n → n < j → slot a w s n = .silent := by
  have m : ∀ n, i ≤ n → n ≤ j → (slot a w s n).central=false := by
    intro n hn
    induction n,hn using Nat.le_induction with
    | base => exact fun _ => ne
    | succ n hn ih =>
      intro le
      rw [← carry]
      have u := ih (by omega)
      have v := h n hn le
      cases e : slot a w s n <;> rw [e] at u v <;> simp_all [Event.central,Event.arrival,Event.live]
  intro n l r
  have u := m n l (by omega)
  have v := h n l r
  cases e : slot a w s n <;> rw [e] at u v <;> simp_all [Event.central,Event.arrival]

theorem centerRun (i : ℕ) (hi : i ≤ 4) (e : (slot a w s i).central=true) :
    ∃ j, i ≤ j ∧ j ≤ 4 ∧ ∀ n, i ≤ n → n < 4 →
      slot a w s n = (Run.initial j).atSlot n := by
  classical
  have ex : ∃ n, i ≤ n ∧ (n=4 ∨ slot a w s n ≠ .follow) := ⟨4,hi,Or.inl rfl⟩
  let j := Nat.find ex
  obtain ⟨l,t⟩ := Nat.find_spec ex
  have u : j ≤ 4 := Nat.find_min' ex ⟨hi,Or.inl rfl⟩
  have before (n) (h : i ≤ n) (r : n < j) : slot a w s n = .follow := by
    by_contra v
    exact Nat.find_min ex r ⟨h,Or.inr v⟩
  refine ⟨j,l,u,?_⟩
  change i ≤ j at l
  change j=4 ∨ slot a w s j ≠ .follow at t
  intro n hn h4
  simp only [Run.atSlot]
  split
  · exact before _ hn (by omega)
  have c : (slot a w s j).central=true := by
    by_cases f : j=i
    · rwa [f]
    have g := before (j-1) (by omega) (by omega)
    have z := carry a w s (j-1)
    rw [g,show j-1+1=j by omega] at z
    exact z.symm
  have d : slot a w s j = .depart := by
    have v := t.resolve_left (by omega)
    cases f : slot a w s j <;> rw [f] at c v <;> simp_all [Event.central]
  split
  · exact (by congr 1 : slot a w s n = slot a w s j).trans d
  apply quiet a w s (j+1) 4 _ _ n (by omega) h4
  · rw [←carry,d];rfl
  intro k hk ku
  apply Bool.eq_false_iff.mpr
  intro g
  have q := usedFar _ _ ((arrivalEq ..).mp g)
  have b := noActivationFromCenter (unitTape a) w (h:=()) (t:=s+i)
    ((sameCenter a w s i).mp e) (k-i) (by omega)
  rw [show s+i+(k-i)=s+k by omega] at b
  exact b q

def Models (r : Run) := r.valid ∧ ∀ n, n < 4 → slot a w s n = r.atSlot n

theorem classify : ∃ r, Models a w s r := by
  by_cases c : (slot a w s 0).central=true
  · obtain ⟨j,_,u,k⟩ := centerRun a w s 0 (by decide) c
    exact ⟨.initial j,u,fun n v => k n (Nat.zero_le _) v⟩
  have ce := Bool.eq_false_iff.mpr c
  by_cases v : ∃ i, i < 4 ∧ (slot a w s i).arrival=true
  · obtain ⟨i,hi,h⟩ := v
    have other (n) (hn : n < 4) (d : n ≠ i) : (slot a w s n).arrival=false := by
      apply Bool.eq_false_iff.mpr
      intro g
      have m := noTwo (unitTape a) w (i:=s) (t:=s+i) (u:=s+n)
        (by omega) (by omega) (by omega) (by omega)
        ((arrivalEq ..).mp h) ((arrivalEq ..).mp g)
      omega
    have pre (n) (hn : n < i) : slot a w s n = .silent :=
      quiet a w s 0 i ce (fun k _ l => other k (by omega) (by omega)) n (Nat.zero_le _) hn
    have post (q : (slot a w s i).live=false) (n) (hn : n < 4) (d : i < n) :
        slot a w s n = .silent :=
      quiet a w s (i+1) 4 ((carry a w s i).symm.trans q)
        (fun k hk l => other k l (by omega)) n d hn
    cases f : slot a w s i <;> rw [f] at h <;> simp only [Event.arrival,Bool.false_eq_true] at h
    · obtain ⟨j,l,u,k⟩ := centerRun a w s (i+1) (by omega) (by rw [← carry,f];rfl)
      refine ⟨.joins i j,⟨l,u⟩,?_⟩
      intro n hn
      simp only [Run.atSlot]
      split
      · exact pre _ (by omega)
      split
      · subst n;exact f
      exact k n (by omega) hn
    · refine ⟨.visit i,hi,?_⟩
      intro n hn
      simp only [Run.atSlot]
      split
      · subst n;exact f
      by_cases m : n < i
      · exact pre n m
      exact post (by rw [f];rfl) n hn (by omega)
    · refine ⟨.send i,hi,?_⟩
      intro n hn
      simp only [Run.atSlot]
      split
      · subst n;exact f
      by_cases m : n < i
      · exact pre n m
      exact post (by rw [f];rfl) n hn (by omega)
  refine ⟨.dark,True.intro,?_⟩
  intro n hn
  exact quiet a w s 0 4 ce (fun k _ l => Bool.eq_false_iff.mpr fun g => v ⟨k,l,g⟩)
    n (Nat.zero_le _) hn

#print axioms classify
end Short2755.Primary.RootGame.Alias29.Reentry
