import Uniform2754OutsideTripleEdgeVisits
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
open Contacts Batch Finset Uniform2754.HighSource Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

def alt (z : Site) (b : Bool) : Site :=
  ⟨(z.val + if b then 1025 else 1024) % 2049, Nat.mod_lt _ (by decide)⟩

theorem stepOrigin (x z : Site) (b c : Bool) (e : step x b = step z c) :
    (x=z ∧ b=c) ∨ (x=alt z c ∧ b= !c) := by
  have asMod (x z : Site) (d : ℕ) (h : Geometry.same x.val ((z.val:ℤ)+d)) :
      x.val=(z.val+d)%2049 := by
    unfold Geometry.same at h
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast x.isLt)] at h
    exact_mod_cast h
  have p := eqChild _ _ _ _ e
  by_cases a : b=c
  · subst b
    have q := Geometry.childInjective p
    unfold Geometry.same at q
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast x.isLt),Int.emod_eq_of_lt (by omega) (by exact_mod_cast z.isLt)] at q
    exact Or.inl ⟨Fin.ext (by exact_mod_cast q),rfl⟩
  have w : b= !c := by cases b <;> cases c <;> simp_all
  have r : (b.toNat:ℤ)=1-c.toNat := by rw [w];cases c <;> decide
  rw [r] at p
  have h := (Geometry.otherParent (bitNat c)).mp p
  refine Or.inr ⟨Fin.ext ?_,w⟩
  cases c
  · exact asMod x z 1024 (by simpa [Bool.toNat] using h)
  · exact asMod x z 1025 (by simpa [Bool.toNat,add_assoc] using h)

def pair (t : ℕ) (z : Site) (b : Bool) : Trace := [(t+1,step z b),(t,z)]

def directSites (w : Path) (C U : Finset ℕ) (t : ℕ) : Trace :=
  let b := !(w.dir t)
  let home := t∈C
  let p := if home then w.site t else alt (w.site t) b
  let d := if home then b else !b
  pair t p (if t∈U then !d else d)

def startSites (w : Path) (t : ℕ) :=
  pair t (alt (w.site t) (w.dir t)) (!(w.dir t))

def raw (w : Path) (A B C U : Finset ℕ) :=
  (A.toList.flatMap (directSites w C U)) ++
  (B.toList.flatMap (startSites w)) ++ (C.toList.map fun t => (t,w.site t))

def listed (w : Path) (A B C U : Finset ℕ) :=
  (raw w A B C U).mergeSort (fun p q => decide (q.1 ≤ p.1))

theorem fitList (l : Trace) (j : ℕ) (hj : j≤46) (bound : ∀ p∈l,p.1 ≤ j) :
    let xs := l.mergeSort (fun p q => decide (q.1 ≤ p.1))
    valid xs ∧ time xs ≤ j := by
  let f (p q : ℕ × Site) := decide (q.1 ≤ p.1)
  have h (xs : Trace) (sort : xs.Pairwise (fun p q => f p q)) (lim : ∀ p∈xs, p.1≤j) :
      valid xs ∧ time xs ≤ j := by
    induction xs with
    | nil => exact ⟨True.intro,Nat.zero_le _⟩
    | cons p xs ih =>
      obtain ⟨s,u⟩ := List.pairwise_cons.mp sort
      have e := ih u (fun a ha => lim _ (List.mem_cons_of_mem _ ha))
      have q := lim _ List.mem_cons_self
      refine ⟨⟨q.trans hj,?_,e.1⟩,q⟩
      cases xs with
      | nil => exact Nat.zero_le _
      | cons b ys => exact of_decide_eq_true (s _ List.mem_cons_self)
  exact h _ (List.pairwise_mergeSort (le:=f)
    (by intro a b c; simp only [f,decide_eq_true_eq];omega)
    (by intro a b; simp only [f,Bool.or_eq_true,decide_eq_true_eq];omega) l)
    (fun p hp => bound _ (List.mem_mergeSort.mp hp))

#print axioms fitList
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
