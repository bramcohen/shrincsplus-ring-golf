import Alias29ContactsGuard
namespace Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section

theorem rootUnique {a b : Path} (ha : (a.site 0).val < 64) (hb : (b.site 0).val < 64)
    (s : a.site 1=b.site 1) : a.site 0=b.site 0 ∧ a.dir 0=b.dir 0 := by
  rw [show 1=0+1 by rfl,a.follows,b.follows] at s
  have h := congrArg Fin.val s
  simp only [step] at h
  have k : a.site 0=b.site 0 := by
    apply Fin.ext
    have bound (x : Bool) : x.toNat ≤ 1 := by cases x <;> decide
    have := bound (a.dir 0)
    have := bound (b.dir 0)
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at h
    omega
  rw [k] at s
  exact ⟨k,stepChoice s⟩

theorem detachedSingleton {a b : Path} {u v : ℕ → ℕ} {g f : GuardWord}
    (ha : (a.site 0).val < 64) (hb : (b.site 0).val < 64)
    (miss : a.site 0 ≠ b.site 0)
    (s : ∀ t, 1 ≤ t → t<44 → Test a b u v t)
    (guard : Guard (fun _ : Unit => endAt a g) (endAt b f)) : False := by
  obtain ⟨⟨_,r⟩,⟨_,t⟩,k⟩ := guard
  have z : a.site 44=b.site 44 := (singletonGuard r t (by simpa using k)).1
  have back (j : ℕ) (hj : j≤43) : a.site (44-j)=b.site (44-j) := by
    induction j with
    | zero => exact z
    | succ j ih =>
      have p := ih (by omega)
      rw [show 44-j=44-(j+1)+1 by omega] at p
      exact (backOne p (s _ (by omega) (by omega))).1
  exact miss (rootUnique ha hb (back 43 (by decide))).1

variable {H : Type} (p : Tapes H) (w : Path)

/-- All sent inputs supply an endpoint for the parent. At a specific digit
they must instead pass the separate rank test. -/
def Sent (t : ℕ) (x : Site) := ∃ h, step (p.pos h t) (!(p.dir h t)) = x
def Visited (t : ℕ) (x : Site) := ∃ h, p.pos h t=x

def Joined : ℕ → ℕ → Site → Prop
  | 0,t,x => Visited p t x
  | n+1,t,x => ∀ b, Joined n (t+1) (step x b) ∨ Sent p t (step x b)

def Sibling (t : ℕ) := step (w.site t) (!(w.dir t))
def GoodSend (u : H → ℕ → ℕ) (v : ℕ → ℕ) (t : ℕ) :=
  ∃ h, step (p.pos h t) (!(p.dir h t)) = Sibling w t ∧ v t ≤ u h t
def Direct (u : H → ℕ → ℕ) (v : ℕ → ℕ) (t : ℕ) :=
  Visited p (t+1) (Sibling w t) ∨ GoodSend p w u v t
def Valid (u : H → ℕ → ℕ) (v : ℕ → ℕ) (t : ℕ) :=
  Joined p (45-t) (t+1) (Sibling w t) ∨ GoodSend p w u v t
def Immediate (t : ℕ) := ∀ b, ∃ h, Pair (p.pos h (t+1)) (step (Sibling w t) b)

theorem visitedJoined (x : Site) (t n : ℕ) (a : Visited p t x) : Joined p n t x := by
  induction n generalizing x t with
  | zero => exact a
  | succ n ih =>
    rw [Joined]
    obtain ⟨h,rfl⟩ := a
    intro b
    by_cases e : b=p.dir h t
    · left;apply ih;exact ⟨h,by rw [e,p.follows]⟩
    · right;exact ⟨h,by rw [show b = !(p.dir h t) by
          cases f : p.dir h t <;> cases b <;> simp_all]⟩

theorem suppliedChild {x : Site} {t : ℕ}
    (a : Visited p (t+1) x ∨ Sent p t x) : ∃ h, Pair (p.pos h t) x := by
  rcases a with ⟨h,rfl⟩|⟨h,rfl⟩
  · rw [p.follows];exact ⟨h,pairStep _ _⟩
  · exact ⟨h,pairStep _ _⟩

theorem alternativePair {t : ℕ} {b : Bool} {h : H}
    (ne : p.pos h (t+1) ≠ Sibling w t)
    (a : Pair (p.pos h (t+1)) (step (Sibling w t) b)) :
    Geometry.same (p.pos h (t+1)).val ((Sibling w t).val + (1024:ℤ)+b.toNat) := by
  obtain ⟨c,q⟩ : ∃ c, step (p.pos h (t+1)) c = step (Sibling w t) b := by
    rcases a with e|e
    · exact ⟨false,e.symm⟩
    · exact ⟨true,e.symm⟩
  have k : c ≠ b := by
    intro e;subst c
    have u := childInjective (eqChild _ _ _ _ q)
    apply ne;apply Fin.ext;unfold Geometry.same at u;omega
  apply (otherParent (bitNat b)).mp
  rw [show 1-(b.toNat:ℤ) = c.toNat by cases c <;> cases b <;> simp_all]
  exact eqChild _ _ _ _ q

theorem alternateFar {t : ℕ} {b : Bool} {h : H}
    (a : Geometry.same (p.pos h (t+1)).val ((Sibling w t).val + (1024:ℤ)+b.toNat)) :
    Far p w (t+1) h := by
  have e : Geometry.same (Sibling w t).val ((w.site (t+1)).val + (1:ℤ)-2*(w.dir t).toNat) := by
    rw [w.follows];unfold Sibling
    cases c : w.dir t <;> simp [Geometry.same,step]
    omega
  refine ⟨1-2*(w.dir t).toNat+b.toNat,?_,?_,?_⟩
  · have i := bitNat (w.dir t);have j := bitNat b;unfold bit at *;omega
  · have i := bitNat (w.dir t);have j := bitNat b;unfold bit at *;omega
  · unfold Geometry.same at *;omega

/-- A repaired direct failure uses two different physical labels. The
incoming bit of the target orders them as inner and outer. -/
theorem immediateLabels {u : H → ℕ → ℕ} {v : ℕ → ℕ} {t : ℕ}
    (miss : ¬Direct p w u v t) (a : Immediate p w t) :
    ∃ h k, h≠k ∧ Far p w (t+1) h ∧ Far p w (t+1) k ∧
      Pair (p.pos h (t+1)) (step (Sibling w t) (w.dir t)) ∧
      Pair (p.pos k (t+1)) (step (Sibling w t) (!(w.dir t))) := by
  have ne (h : H) : p.pos h (t+1) ≠ Sibling w t := fun e => miss (Or.inl ⟨h,e⟩)
  obtain ⟨h,a1⟩ := a (w.dir t)
  obtain ⟨k,a2⟩ := a (!(w.dir t))
  have b := alternativePair p w (ne h) a1
  have c := alternativePair p w (ne k) a2
  refine ⟨h,k,?_,alternateFar p w b,alternateFar p w c,a1,a2⟩
  intro f;subst k;exact ne h (pairParent a1 a2)

theorem deeperChild {u : H → ℕ → ℕ} {v : ℕ → ℕ} {t : ℕ} (ht : t < 44)
    (ok : Valid p w u v t) (miss : ¬Direct p w u v t) (deep : ¬Immediate p w t) :
    ∃ b, Joined p (44-t) (t+2) (step (Sibling w t) b) ∧
      ¬Visited p (t+2) (step (Sibling w t) b) ∧ ¬Sent p (t+1) (step (Sibling w t) b) := by
  have k := ok.resolve_right (fun x => miss (Or.inr x))
  rw [show 45-t=44-t+1 by omega,Joined] at k
  by_contra bad
  apply deep;intro b
  apply suppliedChild
  rcases k b with c|c
  · by_contra h;exact bad ⟨b,c,fun f => h (Or.inl f),fun f => h (Or.inr f)⟩
  · exact Or.inr c

variable {u : H → ℕ → ℕ} {v : ℕ → ℕ}

/-- A canonical case choice does not forbid multiple witness assignments
within one case. Indices in these definitions start at the parent of edge 1. -/
def First (u : H → ℕ → ℕ) (v : ℕ → ℕ) (i : ℕ) :=
  i<44 ∧ ¬Direct p w u v i ∧ ¬Immediate p w i ∧
  ∀ j < i, Direct p w u v j ∨ Immediate p w j

theorem partition (valid : ∀ t<44, Valid p w u v t) :
    (∀ t<44, Direct p w u v t) ∨
    ((∃ t<44, ¬Direct p w u v t) ∧ ∀ t<44, Direct p w u v t ∨ Immediate p w t) ∨
    ∃ i, First p w u v i ∧ ∃ b, Joined p (44-i) (i+2) (step (Sibling w i) b) ∧
      ¬Visited p (i+2) (step (Sibling w i) b) ∧ ¬Sent p (i+1) (step (Sibling w i) b) := by
  classical
  by_cases h : ∀ t<44, Direct p w u v t
  · exact Or.inl h
  right
  push Not at h
  by_cases g : ∀ t<44, Direct p w u v t ∨ Immediate p w t
  · exact Or.inl ⟨h,g⟩
  right
  push Not at g
  let i := Nat.find g
  have a : i<44 ∧ ¬Direct p w u v i ∧ ¬Immediate p w i := Nat.find_spec g
  refine ⟨i,⟨a.1,a.2.1,a.2.2,?_⟩,deeperChild p w a.1 (valid i a.1) a.2.1 a.2.2⟩
  intro j hj
  by_contra bad
  exact Nat.find_min g hj ⟨by omega,fun f => bad (Or.inl f),fun f => bad (Or.inr f)⟩

theorem firstUnique {i j : ℕ} (f : First p w u v i) (g : First p w u v j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim ((g.2.2.2 i h).elim f.2.1 f.2.2.1)
  · exact h
  · exact False.elim ((f.2.2.2 j h).elim g.2.1 g.2.2.1)

theorem allPairsDistinct {t k : ℕ} {i : ℕ}
    (ht : i ≤ t) (lt : t < i+4) (hk : i ≤ k) (lk : k < i+4)
    (mt : ¬Direct p w u v t) (mk : ¬Direct p w u v k) (ne : t≠k) :
    ∀ h b c, Pair (p.pos h (t+1)) (step (Sibling w t) b) →
      ¬Pair (p.pos h (k+1)) (step (Sibling w k) c) := by
  intro h b c a g
  have n1 : p.pos h (t+1) ≠ Sibling w t := fun f => mt (Or.inl ⟨h,f⟩)
  have n2 : p.pos h (k+1) ≠ Sibling w k := fun f => mk (Or.inl ⟨h,f⟩)
  have e := alternateFar p w (alternativePair p w n1 a)
  have f := alternateFar p w (alternativePair p w n2 g)
  have g1 := separated p w e f
  have g2 := separated p w f e
  omega

/-- Exact position fees for terminal inner and outer witnesses. -/
theorem terminalOffset {h : H} {b : Bool}
    (ne : p.pos h 44 ≠ Sibling w 43)
    (hit : Pair (p.pos h 44) (step (Sibling w 43) b)) :
    Geometry.same (4*((p.pos h 44).val-(w.site 44).val : ℤ))
      (if b=w.dir 43 then (if b then -2 else 2)
       else (if b then 6 else -6)) := by
  have k := alternativePair p w ne hit
  rw [show 43+1=44 by decide] at k
  have m : Geometry.same (Sibling w 43).val ((w.site 44).val + (1:ℤ)-2*(w.dir 43).toNat) := by
    rw [show 44=43+1 by decide,w.follows];unfold Sibling
    cases c : w.dir 43 <;> simp [Geometry.same,step]
    omega
  have l : Geometry.same ((p.pos h 44).val-(w.site 44).val : ℤ)
      (1025-2*(w.dir 43).toNat+(b.toNat:ℤ)) := by
    unfold Geometry.same at *;omega
  unfold Geometry.same at l ⊢
  rw [Int.mul_emod,l,← Int.mul_emod]
  cases b <;> cases w.dir 43 <;> decide

theorem silentOuter {h : H}
    (ne : p.pos h 44 ≠ Sibling w 43)
    (hit : Pair (p.pos h 44) (step (Sibling w 43) (!(w.dir 43)))) :
    ¬Touches (p.pos h 44) (w.site 44) := by
  have d := terminalOffset p w ne hit
  intro a
  obtain ⟨b,c,f,g,e⟩ := a
  have r := twiceStep (p.pos h 44) b c
  rw [e] at r
  have s := twiceStep (w.site 44) f g
  have u := bitNat b;have v := bitNat c;have z := bitNat f;have l := bitNat g
  unfold bit at *
  let k : ℤ := 2*f.toNat+g.toNat-(2*b.toNat+c.toNat)
  have j : -3 ≤ k ∧ k ≤ 3 := by unfold k;omega
  have m : Geometry.same (4*((p.pos h 44).val-(w.site 44).val : ℤ)) k := by
    unfold Geometry.same at r s ⊢;unfold k;omega
  have q := Eq.trans (Eq.symm m) d
  cases W : w.dir 43 <;> rw [W] at q <;> simp at q <;> omega


theorem joinedPair {t : ℕ} {x : Site} {h : H} (n : ℕ) (k : Pair (p.pos h t) x) :
    Joined p n (t+1) x ∨ Sent p t x := by
  obtain ⟨b,rfl⟩ : ∃ b, x = step (p.pos h t) b := by
    rcases k with e|e
    · exact ⟨false,e⟩
    · exact ⟨true,e⟩
  by_cases d : b=p.dir h t
  · left;apply visitedJoined;exact ⟨h,by rw [p.follows,d]⟩
  · exact Or.inr ⟨h,by rw [show b= !(p.dir h t) by cases g : p.dir h t <;> cases b <;> simp_all]⟩

theorem joinedTwo {x : Site} (k : ∀ b, ∃ h, Pair (p.pos h 45) (step x b)) :
    Joined p 1 45 x := by
  rw [Joined]
  intro b;obtain ⟨h,e⟩ := k b;exact joinedPair p 0 e

theorem joinedGuard {a : H → GuardWord} {b : GuardWord}
    (g : Guard (fun h => endAt (helper p h) (a h)) (endAt w b)) :
    Joined p 2 44 (w.site 44) := by
  obtain ⟨⟨h,s⟩,⟨k,t⟩,r⟩ := g
  let f := endAt w b
  have m (i : H) : (endAt (helper p i) (a i)).mid = p.pos i 45 :=
    (p.follows i 44).symm
  have S : Pair (p.pos h 45) f.sib := by
    rw [←m]
    rcases s with e|⟨e,_⟩
    · change Pair _ (endAt w b).sib;rw [←e];exact pairStep _ _
    · change Pair _ (endAt w b).sib;rw [←e];exact pairStep _ _
  have T : Pair (p.pos k 45) f.leaf := by
    rw [←m]
    rcases t with ⟨e,_⟩|⟨e,_⟩
    · change Pair _ (endAt w b).leaf;rw [←e];exact pairStep _ _
    · change Pair _ (endAt w b).leaf;rw [←e];exact pairStep _ _
  have mid : Joined p 1 45 f.mid := by
    apply joinedTwo
    intro v
    by_cases e : v=f.v
    · subst v;exact ⟨k,T⟩
    · rw [show v= !f.v by cases q : f.v <;> cases v <;> simp_all]
      exact ⟨h,S⟩
  rw [Joined]
  intro v
  by_cases d : v=f.u
  · subst v;exact Or.inl mid
  rw [show v= !f.u by cases q : f.u <;> cases v <;> simp_all]
  change Joined p 1 45 (endAt w b).opp ∨ Sent p 44 (endAt w b).opp
  rcases r with ⟨i,e|⟨e,_⟩⟩|e
  · rw [←e];exact joinedPair p 1 (pairStep (p.pos i 44) (p.dir i 44))
  · rw [←e];exact joinedPair p 1 (pairStep (p.pos i 44) (!(p.dir i 44)))
  · left;apply joinedTwo
    intro g
    obtain ⟨i,u⟩ := e g
    exact ⟨i,by rw [←m];exact u⟩

theorem joinedStep {t : ℕ} (ht : t < 44)
    (e : Joined p (45-t) (t+1) (w.site (t+1))) (s : Valid p w u v t) :
    Joined p (46-t) t (w.site t) := by
  rw [show 46-t=45-t+1 by omega,Joined]
  intro b
  by_cases d : b=w.dir t
  · rw [d,←w.follows];exact Or.inl e
  rw [show b= !(w.dir t) by cases q : w.dir t <;> cases b <;> simp_all]
  rcases s with z|⟨h,k,_⟩
  · exact Or.inl z
  · exact Or.inr ⟨h,k⟩

theorem joinedSuffix {a : H → GuardWord} {b : GuardWord} {i : ℕ} (hi : i ≤ 44)
    (g : Guard (fun h => endAt (helper p h) (a h)) (endAt w b))
    (s : ∀ t, i ≤ t → t<44 → Valid p w u v t) :
    Joined p (46-i) i (w.site i) := by
  have q (n : ℕ) (hn : i+n≤44) : Joined p (46-(44-n)) (44-n) (w.site (44-n)) := by
    induction n with
    | zero => exact joinedGuard p w g
    | succ n ih =>
      have e := ih (by omega)
      apply joinedStep p w (by omega) _ (s _ (by omega) (by omega))
      rw [show 44-(n+1)+1=44-n by omega,show 45-(44-(n+1))=46-(44-n) by omega]
      exact e
  simpa only [show 44-(44-i)=i by omega] using q (44-i) (by omega)

theorem unitKnown (q : Tapes Unit) (n t : ℕ) {x : Site} (e : Joined q n t x) :
    Known (helper q ()) n t x := by
  induction n generalizing t x with
  | zero =>
    rcases e with ⟨h,rfl⟩
    rfl
  | succ n ih =>
    rw [Known]
    rw [Joined] at e
    intro b
    rcases e b with h|⟨_,h⟩
    · exact Or.inl (ih _ h)
    · exact Or.inr h.symm

theorem unitTest (q : Tapes Unit) {t : ℕ} {u : Unit → ℕ → ℕ}
    (s : Valid q w u v t) : Test (helper q ()) w (u ()) v t := by
  rcases s with h|⟨_,e,d⟩
  · exact Or.inl (unitKnown q _ _ h)
  · exact Or.inr ⟨e.symm,d⟩

#print axioms detachedSingleton
#print axioms partition
#print axioms immediateLabels
#print axioms allPairsDistinct
#print axioms silentOuter
#print axioms joinedSuffix
#print axioms unitTest
end
end Short2755.Primary.RootGame.Alias29.Contacts
