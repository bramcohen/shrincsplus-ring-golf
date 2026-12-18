import Alias29Contacts
namespace Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section

def Pair (x y : Site) := y = step x false ∨ y = step x true
def Touches (x y : Site) := ∃ b c d e, step (step x b) c = step (step y d) e
def Support (z : ℤ) := ∃ a : ℤ,
    (a=0 ∨ a=512 ∨ a= -512 ∨ a=513 ∨ a= -513 ∨ a=1024 ∨ a= -1024) ∧ Geometry.same a z

theorem pairStep (x : Site) (b : Bool) : Pair x (step x b) := by cases b <;> simp [Pair]
theorem stepDiff (x : Site) (b : Bool) : step x b ≠ step x (!b) := by
  cases b
  · exact distinct x
  · exact Ne.symm (distinct x)

theorem pairParent {x y : Site} {b : Bool}
    (s : Pair x (step y b)) (t : Pair x (step y (!b))) : x=y := by
  have p : Pair x (step y false) ∧ Pair x (step y true) := by
    cases b
    · exact ⟨s,t⟩
    · exact ⟨t,s⟩
  obtain ⟨u,v⟩ := p
  rcases u with a|a
  · have q := childInjective (eqChild _ _ _ _ a)
    unfold Geometry.same at q
    apply Fin.ext;omega
  · rcases v with c|c
    · have f := eqChild _ _ _ _ a
      have g := eqChild _ _ _ _ c
      simp only [child,Bool.toNat_true,Bool.toNat_false, Nat.cast_one,Nat.cast_zero] at f g
      omega
    · exact False.elim (distinct y (a.trans c.symm))

theorem stepChoice {x : Site} {b c : Bool} (e : step x b = step x c) : b=c := by
  cases b <;> cases c
  · rfl
  · exact False.elim (distinct x e)
  · exact False.elim (distinct x e.symm)
  · rfl

theorem twiceStep (x : Site) (b c : Bool) :
    Geometry.same (4*x.val+2*b.toNat+c.toNat) (step (step x b) c).val := by
  simp only [Geometry.same,step,Int.natCast_emod,Int.natCast_add,Int.natCast_mul]
  omega

theorem fourCancel {a z t : ℤ} (h : Geometry.same (4*z) t)
    (f : Geometry.same (4*a) t) : Geometry.same a z := by
  apply same_of_double
  apply same_of_double
  rw [←mul_assoc,←mul_assoc,show (2:ℤ)*2=4 by decide]
  exact Eq.trans f (Eq.symm h)

theorem touchSupport {x y : Site} (t : Touches x y) : Support ((x.val : ℤ) - y.val) := by
  obtain ⟨b,c,d,e,k⟩ := t
  have a := twiceStep x b c
  rw [k] at a
  have f := twiceStep y d e
  let v : ℤ := 2*d.toNat+e.toNat-(2*b.toNat+c.toNat)
  have h : Geometry.same (4*((x.val : ℤ)-y.val)) v := by
    unfold v
    unfold Geometry.same at *
    omega
  have l : -3 ≤ v ∧ v ≤ 3 := by
    have u := bitNat b;have s := bitNat c;have o := bitNat d;have p := bitNat e
    unfold bit at u s o p
    unfold v;omega
  unfold Support
  have choices : v= -3 ∨ v= -2 ∨ v= -1 ∨ v=0 ∨ v=1 ∨ v=2 ∨ v=3 := by omega
  rcases choices with r|r|r|r|r|r|r <;> rw [r] at h
  · exact ⟨-513, by omega, fourCancel h (by unfold Geometry.same;decide)⟩
  · exact ⟨1024,by omega,fourCancel h (by unfold Geometry.same;decide)⟩
  · exact ⟨512,by omega,fourCancel h (by unfold Geometry.same;decide)⟩
  · exact ⟨0,by omega,fourCancel h (by unfold Geometry.same;decide)⟩
  · exact ⟨-512,by omega,fourCancel h (by unfold Geometry.same;decide)⟩
  · exact ⟨-1024,by omega,fourCancel h (by unfold Geometry.same;decide)⟩
  · exact ⟨513,by omega,fourCancel h (by unfold Geometry.same;decide)⟩

theorem supportSeparated {z d : ℤ} (a : Support z) (e : Geometry.same d z)
    (lo : -512 < d) (hi : d < 512) : d=0 := by
  obtain ⟨x,l,q⟩ := a
  have k : Geometry.same d x := Eq.trans e (Eq.symm q)
  by_cases v : x<d
  · exact False.elim (different v (by omega) (Eq.symm k))
  by_cases u : d<x
  · exact False.elim (different u (by omega) k)
  omega

variable {H : Type} (p : Tapes H) (w : Path)

theorem physicalGap (t n : ℕ) (h : H) {d : ℤ}
    (e : Geometry.same d ((p.pos h t).val-(w.site t).val : ℤ)) :
    Geometry.gap d n ((p.pos h (t+n)).val-(w.site (t+n)).val : ℤ) := by
  obtain ⟨a,b,c,l,u,v,r⟩ := tapeGap
    (tapeReach (p.pos h) (p.dir h) (p.follows h) t n)
    (tapeReach w.site w.dir w.follows t n)
  refine ⟨a,b,c,l,u,v,?_⟩
  unfold Geometry.same at e r ⊢
  rw [Int.sub_emod,Int.add_emod,Int.mul_emod,e,←Int.mul_emod,←Int.add_emod,←Int.sub_emod]
  exact r

/-- A released helper cannot supply any guard atom before its allowed age.
The elapsed count starts immediately after the actual departure bit. -/
theorem noEarlyGuard {t n : ℕ} {h : H} {d : ℤ}
    (e : Geometry.same d ((p.pos h t).val-(w.site t).val : ℤ))
    (ne : d ≠ 0)
    (young : (-1 ≤ d ∧ d ≤ 1 ∧ n ≤ 8) ∨ (-2 ≤ d ∧ d ≤ 2 ∧ n ≤ 7) ∨
       (-4 ≤ d ∧ d ≤ 4 ∧ n ≤ 6)) :
    ¬Touches (p.pos h (t+n)) (w.site (t+n)) := by
  intro hit
  have a := touchSupport hit
  have b := physicalGap p w t n h e
  rcases young with ⟨g,r,s⟩|⟨g,r,s⟩|⟨g,r,s⟩
  all_goals
    obtain ⟨z,f,l,u,i,j⟩ := gapBound b g r
    have v := size_mono s
  · change _ ≤ 256 at v
    have := supportSeparated a f (by omega) (by omega)
    omega
  · change _ ≤ 128 at v
    have := supportSeparated a f (by omega) (by omega)
    omega
  · change _ ≤ 64 at v
    have := supportSeparated a f (by omega) (by omega)
    omega

/-- A target guard word or a helper guard word. -/
structure GuardWord where
  a : ℕ
  b : ℕ
  c : ℕ
  first : a ≤ 11
  second : b ≤ 13
  total : a+b+c=22

/-- The physical two guard directions and their word at one owner. -/
structure End where
  x : Site
  u : Bool
  v : Bool
  word : GuardWord

def End.mid (a : End) := step a.x a.u
def End.opp (a : End) := step a.x (!a.u)
def End.leaf (a : End) := step a.mid a.v
def End.sib (a : End) := step a.mid (!a.v)

def GuardR (a b : End) := a.mid = b.opp ∨ (a.opp = b.opp ∧ b.word.a ≤ a.word.a)
def GuardS (a b : End) := a.leaf = b.sib ∨ (a.sib = b.sib ∧ b.word.b ≤ a.word.b)
def GuardT (a b : End) := (a.leaf = b.leaf ∧ b.word.c ≤ a.word.c) ∨
    (a.sib = b.leaf ∧ a.word.b = 13 ∧ b.word.c = 0)
def GuardX (a b : End) (v : Bool) := Pair a.mid (step b.opp v)
def Guard (a : H → End) (b : End) :=
  (∃ h, GuardS (a h) b) ∧ (∃ h, GuardT (a h) b) ∧
  ((∃ h, GuardR (a h) b) ∨ (∀ v, ∃ h, GuardX (a h) b v))

def Affects (a b : End) := GuardR a b ∨ GuardS a b ∨ GuardT a b ∨ ∃ v, GuardX a b v

theorem affectsTouch {a b : End} (e : Affects a b) : Touches a.x b.x := by
  rcases e with (h|⟨h,_⟩)|(h|⟨h,_⟩)|(⟨h,_⟩|⟨h,_⟩)|⟨v,h|h⟩
  · exact ⟨a.u,false,!b.u,false,congrArg (fun z => step z false) h⟩
  · exact ⟨!a.u,false,!b.u,false,congrArg (fun z => step z false) h⟩
  · exact ⟨a.u,a.v,b.u,!b.v,h⟩
  · exact ⟨a.u,!a.v,b.u,!b.v,h⟩
  · exact ⟨a.u,a.v,b.u,b.v,h⟩
  · exact ⟨a.u,!a.v,b.u,b.v,h⟩
  · exact ⟨a.u,false,!b.u,v,h.symm⟩
  · exact ⟨a.u,true,!b.u,v,h.symm⟩

def endAt (a : Path) (g : GuardWord) : End := ⟨a.site 44,a.dir 44,a.dir 45,g⟩
def helper (h : H) : Path := ⟨p.pos h,p.dir h,p.follows h⟩

theorem guardSupport {h : H} {a b : GuardWord}
    (e : Affects (endAt (helper p h) a) (endAt w b)) :
    Support ((p.pos h 44).val-(w.site 44).val : ℤ) :=
  touchSupport (affectsTouch e)

theorem wordEq {a b : GuardWord} (u : a.a=b.a) (v : a.b=b.b) (w : a.c=b.c) : a=b := by
  cases a; cases b; simp_all

theorem singletonGuard {a b : End} (s : GuardS a b) (t : GuardT a b)
    (r : GuardR a b ∨ ∀ v, GuardX a b v) :
    a.x=b.x ∧ a.u=b.u ∧ a.word=b.word ∧
      (a.v=b.v ∨ (a.word.a=9 ∧ a.word.b=13 ∧ a.word.c=0)) := by
  have pm : a.mid=b.mid := by
    apply pairParent (b:=b.v)
    · rcases t with ⟨f,_⟩|⟨f,_⟩
      · rw [←show a.leaf = step b.mid b.v from f]; exact pairStep _ _
      · rw [←show a.sib = step b.mid b.v from f]; exact pairStep _ _
    · rcases s with f|⟨f,_⟩
      · rw [←show a.leaf = step b.mid (!b.v) from f]; exact pairStep _ _
      · rw [←show a.sib = step b.mid (!b.v) from f]; exact pairStep _ _
  have ne : a.mid ≠ b.opp := pm ▸ stepDiff b.x b.u
  have ra : a.opp=b.opp ∧ b.word.a ≤ a.word.a := by
    rcases r with (m|m)|m
    · contradiction
    · exact m
    · exact False.elim (ne (pairParent (b:=false) (m _) (m _)))
  have xeq : a.x=b.x := pairParent (b:=b.u)
    (by change Pair a.x b.mid;rw [←pm];exact pairStep _ _)
    (by change Pair a.x b.opp;rw [←ra.1];exact pairStep _ _)
  have ueq : a.u=b.u := by
    unfold End.mid at pm
    rw [xeq] at pm
    exact stepChoice pm
  refine ⟨xeq,ueq,?_⟩
  have z := ra.2
  have ah := a.word.total;have bh := b.word.total;have cap := b.word.second
  by_cases v : a.v=b.v
  · have l : a.leaf ≠ b.sib := by unfold End.leaf End.sib;rw [pm,v];exact stepDiff _ _
    have d := (s.resolve_left l).2
    have k := (t.resolve_right (fun h => l (by
      unfold End.sib End.leaf at *
      rw [pm,v] at h ⊢;exact h.1.symm))).2
    refine ⟨?_,Or.inl v⟩
    exact wordEq (by omega) (by omega) (by omega)
  · have l : a.leaf ≠ b.leaf := by
      unfold End.leaf;rw [pm];exact fun h => v (stepChoice h)
    obtain ⟨_,f,g⟩ := t.resolve_left (fun h => l h.1)
    refine ⟨?_,Or.inr (by omega)⟩
    exact wordEq (by omega) (by omega) (by omega)

/-- One helper gives no additional parent by joining disclosed children.
Depth zero of the recursion means a visited terminal leaf. -/
def Known (a : Path) : ℕ → ℕ → Site → Prop
  | 0,t,x => x=a.site t
  | n+1,t,x => ∀ b, Known a n (t+1) (step x b) ∨
      step x b = step (a.site t) (!(a.dir t))

theorem noNewParent (a : Path) (n t : ℕ) (x : Site) (k : Known a n t x) :
    x=a.site t := by
  induction n generalizing x t with
  | zero => exact k
  | succ n ih =>
    rw [Known] at k
    have f (b : Bool) : Pair (a.site t) (step x b) := by
      rcases k b with r|r
      · rw [ih _ _ r,a.follows];exact pairStep _ _
      · rw [r];exact pairStep _ _
    exact (pairParent (b:=false) (f _) (f _)).symm

/-- An ordinary sibling may be known by a join or supplied by a disclosure.
The digit comparison on disclosed inputs is kept, including at digit zero. -/
def Test (a b : Path) (u v : ℕ → ℕ) (t : ℕ) :=
  Known a (45-t) (t+1) (step (b.site t) (!(b.dir t))) ∨
    (step (b.site t) (!(b.dir t)) = step (a.site t) (!(a.dir t)) ∧ v t ≤ u t)

theorem backOne {a b : Path} {u v : ℕ → ℕ} {t : ℕ}
    (e : a.site (t+1)=b.site (t+1)) (s : Test a b u v t) :
    a.site t=b.site t ∧ a.dir t=b.dir t ∧ v t ≤ u t := by
  rw [a.follows,b.follows] at e
  rcases s with k|⟨f,g⟩
  · have bad := noNewParent _ _ _ _ k
    rw [a.follows,e] at bad
    exact False.elim (stepDiff _ _ bad.symm)
  · have q := pairParent (x:=a.site t) (y:=b.site t) (b:=b.dir t)
      (by rw [←e];exact pairStep _ _) (by rw [f];exact pairStep _ _)
    rw [q] at e
    exact ⟨q,stepChoice e,g⟩

theorem singletonPrefix {a b : Path} {u v : ℕ → ℕ} {n : ℕ}
    (e : a.site n=b.site n) (s : ∀ t<n, Test a b u v t) :
    a.site 0=b.site 0 ∧ ∀ t<n, a.dir t=b.dir t ∧ v t ≤ u t := by
  induction n with
  | zero => exact ⟨e,by simp⟩
  | succ n ih =>
    obtain ⟨x,f⟩ := backOne e (s n (by omega))
    obtain ⟨l,h⟩ := ih x (fun t j => s t (by omega))
    refine ⟨l,fun t ht => ?_⟩
    by_cases eq : t=n
    · subst t; exact f
    · exact h t (by omega)

def Fixed (u : ℕ → ℕ) (i : ℕ) := u i + u (i+1) + u (i+2) + u (i+3)
theorem singletonAll {a b : Path} {u v : ℕ → ℕ} {g f : GuardWord}
    (s : ∀ t<44, Test a b u v t) (tot : ∀ i<11, Fixed u (4*i)=Fixed v (4*i))
    (guard : Guard (fun _ : Unit => endAt a g) (endAt b f)) :
    a.site 0=b.site 0 ∧ (∀ t<44, a.dir t=b.dir t ∧ u t=v t) ∧
    a.dir 44=b.dir 44 ∧ g=f ∧
      (a.dir 45=b.dir 45 ∨ (g.a=9 ∧ g.b=13 ∧ g.c=0)) := by
  obtain ⟨⟨_,r⟩,⟨_,t⟩,k⟩ := guard
  obtain ⟨q,z⟩ := singletonGuard r t (by simpa using k)
  obtain ⟨root,all⟩ := singletonPrefix (a:=a) (b:=b) (n:=44) q s
  refine ⟨root,fun i hi => ⟨(all i hi).1,?_⟩,z⟩
  let j := 4*(i/4)
  have m : Fixed u j=Fixed v j := tot (i/4) (by omega)
  unfold Fixed at m
  have r0 := (all j (by unfold j;omega)).2
  have r1 := (all (j+1) (by unfold j;omega)).2
  have r2 := (all (j+2) (by unfold j;omega)).2
  have r3 := (all (j+3) (by unfold j;omega)).2
  have ii : i=j ∨ i=j+1 ∨ i=j+2 ∨ i=j+3 := by unfold j;omega
  rcases ii with h|h|h|h <;> rw [h] <;> omega

#print axioms guardSupport
#print axioms noEarlyGuard
#print axioms singletonAll
end
end Short2755.Primary.RootGame.Alias29.Contacts
