import Alias29PinEndUnique
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Partial
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000
namespace Run
def valid8 : Run → Prop
  | dark => True
  | initial j => j ≤ 8
  | joins i j => i < j ∧ j ≤ 8
  | visit i | send i => i < 8

end Run
namespace Partial
variable (a w : Path)
theorem centerRun8 (i : ℕ) (hi : i ≤ 8) (e : (slot a w 36 i).central=true) :
    ∃ j, i ≤ j ∧ j ≤ 8 ∧ ∀ n, i ≤ n → n < 8 →
      slot a w 36 n = (Run.initial j).atSlot n := by
  classical
  have ex : ∃ n, i ≤ n ∧ (n=8 ∨ slot a w 36 n ≠ .follow) := ⟨8,hi,Or.inl rfl⟩
  let j := Nat.find ex
  obtain ⟨l,t⟩ := Nat.find_spec ex
  have u : j ≤ 8 := Nat.find_min' ex ⟨hi,Or.inl rfl⟩
  have before (n) (h : i ≤ n) (r : n < j) : slot a w 36 n = .follow := by
    by_contra v
    exact Nat.find_min ex r ⟨h,Or.inr v⟩
  refine ⟨j,l,u,?_⟩
  change i ≤ j at l
  change j=8 ∨ slot a w 36 j ≠ .follow at t
  intro n hn h4
  simp only [Run.atSlot]
  split
  · exact before _ hn (by omega)
  have c : (slot a w 36 j).central=true := by
    by_cases f : j=i
    · rwa [f]
    have g := before (j-1) (by omega) (by omega)
    have z := carry a w 36 (j-1)
    rw [g,show j-1+1=j by omega] at z
    exact z.symm
  have d : slot a w 36 j = .depart := by
    have v := t.resolve_left (by omega)
    cases f : slot a w 36 j <;> rw [f] at c v <;> simp_all [Event.central]
  split
  · exact (by congr 1 : slot a w 36 n = slot a w 36 j).trans d
  apply quiet a w 36 (j+1) 8 _ _ n (by omega) h4
  · rw [←carry,d];rfl
  intro k hk ku
  apply Bool.eq_false_iff.mpr
  intro g
  have q := usedAlias _ _ ((arrivalEq ..).mp g)
  have z := noCenterAlias ((sameCenter a w 36 i).mp e) (n:=k-i) (by omega)
  rw [show 36+i+(k-i)=36+k by omega] at z
  exact z q

def Models8 (r : Run) := r.valid8 ∧ ∀ n, n < 8 → slot a w 36 n = r.atSlot n

theorem classify8 : ∃ r, Models8 a w r := by
  by_cases c : (slot a w 36 0).central=true
  · obtain ⟨j,_,u,k⟩ := centerRun8 a w 0 (by decide) c
    exact ⟨.initial j,u,fun n v => k n (Nat.zero_le _) v⟩
  have ce := Bool.eq_false_iff.mpr c
  by_cases v : ∃ i, i < 8 ∧ (slot a w 36 i).arrival=true
  · obtain ⟨i,hi,h⟩ := v
    have other (n) (hn : n < 8) (d : n ≠ i) : (slot a w 36 n).arrival=false := by
      apply Bool.eq_false_iff.mpr
      intro g
      have m := endUnique (a:=a) (w:=w) (i:=i) (j:=n) (by omega) (by omega)
        (usedAlias _ _ ((arrivalEq ..).mp h)) (usedAlias _ _ ((arrivalEq ..).mp g))
      omega
    have pre (n) (hn : n < i) : slot a w 36 n = .silent :=
      quiet a w 36 0 i ce (fun k _ l => other k (by omega) (by omega)) n (Nat.zero_le _) hn
    have post (q : (slot a w 36 i).live=false) (n) (hn : n < 8) (d : i < n) :
        slot a w 36 n = .silent :=
      quiet a w 36 (i+1) 8 ((carry a w 36 i).symm.trans q)
        (fun k hk l => other k l (by omega)) n d hn
    cases f : slot a w 36 i <;> rw [f] at h <;> simp only [Event.arrival,Bool.false_eq_true] at h
    · obtain ⟨j,l,u,k⟩ := centerRun8 a w (i+1) (by omega) (by rw [← carry,f];rfl)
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
  exact quiet a w 36 0 8 ce (fun k _ l => Bool.eq_false_iff.mpr fun g => v ⟨k,l,g⟩)
    n (Nat.zero_le _) hn

#print axioms classify8
end Partial
end Short2755.Primary.RootGame.Alias29.Reentry
