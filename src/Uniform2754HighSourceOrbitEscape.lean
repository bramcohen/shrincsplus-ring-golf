import Alias29ContactsReturn
import Uniform2754HighSourceOrbitInvoice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 19000
section
section
def apart (a w : Site) (r : ℤ) := closeTo a w r ∧ a≠w
def offset (a w : Site) (d : ℤ) := Geometry.same ((a.val:ℤ)-w.val) d
def outer (a w : Site) := offset a w 1023 ∨ offset a w (-1023)
def leave (a w : Site) := apart a w 2 ∨ outer a w

theorem miss {a w : Site} {r : ℤ} (h : apart a w r) (small : r≤1023) (b c : Bool) :
    step a b≠step w c := by
  obtain ⟨⟨d,l,u,e⟩,ne⟩ := h
  intro hit
  exact aliasSeparated (aliasNeeded ne hit) (Eq.symm e : Geometry.same d ((a.val:ℤ)-w.val))
    (by omega) (by omega)

theorem spread {a w : Site} {r : ℤ} (h : apart a w r) (bound : r≤511) (b c : Bool) :
    apart (step a b) (step w c) (2*r+1) :=
  ⟨nearChild h.1 b c,miss h (by omega) b c⟩

theorem outerApart {a w : Site} (h : outer a w) : apart a w 1023 := by
  refine ⟨?_,?_⟩
  · rcases h with h|h
    · exact ⟨1023,by decide,by decide,h⟩
    exact ⟨-1023,by decide,by decide,h⟩
  rintro rfl
  simp [outer,offset,Geometry.same] at h

theorem away {a w : Site} (h : outer a w) (b c : Bool) :
    apart (step a b) (step w c) 4 := by
  have ap := outerApart h
  unfold outer offset Geometry.same at h
  have h' : Geometry.same ((a.val:ℤ)*2-2*w.val) (-3) ∨
      Geometry.same ((a.val:ℤ)*2-2*w.val) 3 := by unfold Geometry.same;omega
  obtain ⟨s,d,p⟩ : ∃ s : ℤ,(s = -3 ∨ s=3) ∧ Geometry.same ((a.val:ℤ)*2-2*w.val) s :=
    h'.elim (fun e => ⟨-3,Or.inl rfl,e⟩) (fun e => ⟨3,Or.inr rfl,e⟩)
  constructor
  · refine ⟨s+b.toNat-c.toNat,?_,?_,?_⟩
    · cases b <;> cases c <;> simp <;> omega
    · cases b <;> cases c <;> simp <;> omega
    unfold Geometry.same at *
    simp only [step]
    omega
  exact miss ap le_rfl b c

theorem rise {a w : Site} (h : leave a w) (b c : Bool) :
    apart (step a b) (step w c) 5 := by
  rcases h with h|h
  · exact spread h (by decide) b c
  obtain ⟨⟨d,l,u,e⟩,ne⟩ := away h b c
  exact ⟨⟨d,by omega,by omega,e⟩,ne⟩

variable {a w : Path} {r : ℤ} {j : ℕ}
theorem distance (h : apart (a.site j) (w.site j) r) (d : ℕ)
    (small : (r+1)*size d≤1024) :
    apart (a.site (j+d)) (w.site (j+d)) ((r+1)*size d-1) := by
  induction d with
  | zero => simpa [size] using h
  | succ d ih =>
    rw [size_succ,←mul_assoc,mul_comm (r+1) 2,mul_assoc] at small
    rw [←Nat.add_assoc,Path.follows,Path.follows,size_succ,
      show (r+1)*(2*size d)-1=2*((r+1)*size d-1)+1 by ring]
    exact spread (ih (by omega)) (by omega) _ _

theorem noPair {a w : Site} {r : ℤ} (h : apart a w r) (small : r≤1023) (c : Bool) :
    ¬Pair a (step w c) := by
  rintro (f|f)
  · exact miss h small _ _ f.symm
  exact miss h small _ _ f.symm

theorem shortDistance (h : leave (a.site j) (w.site j)) (d : ℕ) (small : d≤7) :
    apart (a.site (j+1+d)) (w.site (j+1+d)) (6*size d-1) := by
  have z : apart (a.site (j+1)) (w.site (j+1)) 5 := by
    rw [Path.follows,Path.follows]
    exact rise h _ _
  exact distance z d (by interval_cases d <;> decide)
#print axioms shortDistance
#print axioms noPair
end

variable (a w : Path)
def ready (t : ℕ) : Prop := ∃ j,1≤j ∧ j≤t ∧ leave (a.site j) (w.site j)
def narrow (t : ℕ) : Prop := ∃ j,1≤j ∧ j≤t ∧ apart (a.site j) (w.site j) 1

theorem nearReady {t j : ℕ} {r : ℤ} (h : closeTo (a.site j) (w.site j) r)
    (low : 1≤j) (top : j≤t) (small : r≤2) (last : a.site t≠w.site t) :
    ready a w t := by
  induction t,top using Nat.le_induction with
  | base =>
    obtain ⟨d,l,u,m⟩ := h
    exact ⟨j,low,le_rfl,Or.inl ⟨⟨d,by omega,by omega,m⟩,last⟩⟩
  | succ t le ih =>
    by_cases eq : a.site t=w.site t
    · refine ⟨t+1,by omega,le_rfl,Or.inl ⟨?_,last⟩⟩
      rw [Path.follows,Path.follows,eq]
      obtain ⟨d,l,u,m⟩ := nearChild (samePoint (w.site t)) (a.dir t) (w.dir t)
      exact ⟨d,by omega,by omega,m⟩
    obtain ⟨s,x,y,z⟩ := ih eq
    exact ⟨s,x,by omega,z⟩

theorem ownerNarrow {t : ℕ} (start : a.site 0=w.site 0) (stop : a.site t≠w.site t) :
    narrow a w t := by
  induction t with
  | zero => contradiction
  | succ t ih =>
    by_cases eq : a.site t=w.site t
    · refine ⟨t+1,by omega,le_rfl,?_,stop⟩
      rw [Path.follows,Path.follows,eq]
      exact nearChild (samePoint (w.site t)) _ _
    obtain ⟨s,x,y,z⟩ := ih eq
    exact ⟨s,x,by omega,z⟩

theorem directNarrow {j t : ℕ} (visit : a.site (j+1)=Sibling w j) (le : j<t) :
    narrow a w t := by
  refine ⟨j+1,by omega,by omega,?_,?_⟩
  · rw [visit,Sibling,Path.follows]
    exact nearChild (samePoint (w.site j)) _ _
  rw [visit,Sibling,Path.follows]
  exact (stepDiff _ _).symm

theorem siblingDiff (j : ℕ) :
    offset (w.site (j+1)) (Sibling w j) (2*(w.dir j).toNat-1) := by
  rw [Path.follows,Sibling]
  unfold offset Geometry.same
  cases b : w.dir j <;> simp [step] <;> omega

theorem narrowReady {t : ℕ} (h : narrow a w t) : ready a w t := by
  obtain ⟨j,p,q,⟨d,l,u,m⟩,ne⟩ := h
  exact ⟨j,p,q,Or.inl ⟨⟨d,by omega,by omega,m⟩,ne⟩⟩

theorem sameSibling {j : ℕ} (h : Sibling a j=Sibling w j) :
    closeTo (a.site (j+1)) (w.site (j+1)) 2 := by
  refine ⟨2*((a.dir j).toNat:ℤ)-2*(w.dir j).toNat,?_,?_,?_⟩
  · cases a.dir j <;> cases w.dir j <;> decide
  · cases a.dir j <;> cases w.dir j <;> decide
  have u := siblingDiff a j
  have v := siblingDiff w j
  rw [h] at u
  unfold offset Geometry.same at *
  omega

theorem pairReady {j t : ℕ} {c : Bool} (h : Pair (a.site (j+1)) (step (Sibling w j) c))
    (le : j+1<t) (last : a.site t≠w.site t) : ready a w t := by
  by_cases eq : a.site (j+1)=Sibling w j
  · exact narrowReady a w (directNarrow a w eq (by omega))
  have al : AliasSite (a.site (j+1)) (Sibling w j) := by
    rcases h with h|h <;> exact aliasNeeded eq h.symm
  have diff : outer (a.site (j+1)) (w.site (j+1)) ∨ AliasSite (a.site (j+1)) (w.site (j+1)) := by
    have d := siblingDiff w j
    clear h eq last le
    unfold AliasSite outer offset Geometry.same at *
    cases e : w.dir j <;> rw [e] at d <;> simp only [Bool.toNat_true,Bool.toNat_false] at d <;> omega
  rcases diff with h|h
  · exact ⟨j+1,by omega,le.le,Or.inr h⟩
  apply nearReady a w (j:=j+1+1) (r:=2) _ (by omega) le le_rfl last
  rw [Path.follows a (j+1),Path.follows w (j+1)]
  rcases h with h|h
  · refine ⟨-1+((a.dir (j+1)).toNat:ℤ)-(w.dir (j+1)).toNat,?_,?_,?_⟩
    · cases a.dir (j+1) <;> cases w.dir (j+1) <;> decide
    · cases a.dir (j+1) <;> cases w.dir (j+1) <;> decide
    unfold Geometry.same at *
    simp only [step]
    omega
  refine ⟨1+((a.dir (j+1)).toNat:ℤ)-(w.dir (j+1)).toNat,?_,?_,?_⟩
  · cases a.dir (j+1) <;> cases w.dir (j+1) <;> decide
  · cases a.dir (j+1) <;> cases w.dir (j+1) <;> decide
  unfold Geometry.same at *
  simp only [step]
  omega
#print axioms pairReady
#print axioms sameSibling
end

variable {a w : Path} {j t : ℕ}

theorem apart2 (p : apart (a.site j) (w.site j) 1) :
    leave (a.site j) (w.site j) := by
  obtain ⟨⟨d,l,u,z⟩,n⟩ := p
  exact Or.inl ⟨⟨d,by omega,by omega,z⟩,n⟩

theorem departed (p : leave (a.site j) (w.site j)) (le : j≤t) (hi : t<j+9) :
    apart (a.site t) (w.site t) 1023 := by
  rcases le.eq_or_lt with e|e
  · subst t
    rcases p with h|h
    · obtain ⟨⟨d,l,u,z⟩,n⟩ := h
      exact ⟨⟨d,by omega,by omega,z⟩,n⟩
    exact outerApart h
  have u : t-(j+1)≤7 := by omega
  have q := size_mono u
  change _ ≤ 128 at q
  have h := shortDistance p (t-(j+1)) u
  rw [Nat.add_sub_of_le e] at h
  obtain ⟨⟨d,l,v,z⟩,n⟩ := h
  exact ⟨⟨d,by omega,by omega,z⟩,n⟩

theorem stillNarrow (p : apart (a.site j) (w.site j) 1) (le : j≤t) (hi : t<j+10) :
    apart (a.site t) (w.site t) 1023 := by
  have u : t-j≤9 := by omega
  have q := size_mono u
  change _ ≤ 512 at q
  have h := distance p (t-j) (by omega)
  rw [Nat.add_sub_of_le le] at h
  obtain ⟨⟨d,l,v,z⟩,n⟩ := h
  exact ⟨⟨d,by omega,by omega,z⟩,n⟩

theorem escape (p : leave (a.site j) (w.site j)) (low : 1≤j) (le : j≤t) (hi : t<8) :
    a.site (t+1)≠Sibling w t ∧ Sibling a t≠Sibling w t ∧
      ∀ c,¬Pair (a.site (t+1)) (step (Sibling w t) c) := by
  have z := departed p le (show t<j+9 by omega)
  rw [Path.follows,Sibling,Sibling]
  refine ⟨miss z le_rfl _ _,miss z le_rfl _ _,?_⟩
  intro c
  rcases le.eq_or_lt with h|h
  · subst t
    exact noPair (rise p _ _) (by decide) c
  have u : t-(j+1)≤5 := by omega
  have q := size_mono u
  change _ ≤ 32 at q
  have e := shortDistance p (t-(j+1)) (by omega)
  rw [Nat.add_sub_of_le h] at e
  exact noPair (spread e (by omega) _ _) (by omega) c

theorem neverVisit (p : leave (a.site j) (w.site j)) (low : 1≤j) (le : j≤t) (hi : t<8) :
    ¬(a.site (t+1)=Sibling w t) := (escape p low le hi).1
#print axioms escape
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last
