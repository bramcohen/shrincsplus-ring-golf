import Alias29Geometry
import Alias29Owners
namespace Short2755.Primary.RootGame.Alias29.Contacts
noncomputable section
section
open Finset _root_.Short2755.Primary.RootGame.Alias29.Geometry
/-- A target can start at any root, with the full direction stream left explicit. -/
structure Path where
  site : ℕ → Site
  dir : ℕ → Bool
  follows : ∀ t, site (t+1) = step (site t) (dir t)

def Path.cursor (w : Path) (t : ℕ) : Cursor := (t,w.site t)
theorem Path.next (w : Path) (t : ℕ) :
    w.cursor (t+1) = advance (w.cursor t) (w.dir t) := by
  simp [Path.cursor,advance,w.follows]

variable {H : Type} [Fintype H] (p : Tapes H) (w : Path)

/-- Used includes visits to either child and sends to the required sibling.
The unneeded case of a silent send to the center is left out. -/
def Used (t : ℕ) (h : H) : Prop :=
  p.pos h t ≠ w.site t ∧
  (p.pos h (t+1) = step (w.site t) false ∨ p.pos h (t+1) = step (w.site t) true ∨
   step (p.pos h t) (!(p.dir h t)) = step (w.site t) (!(w.dir t)))

def Extra (t : ℕ) (h : H) : Prop := Used p w t h ∧ p.incoming (w.cursor t) h = 0

/-- Include the outer parent as well as both alternate parents. -/
def Far (t : ℕ) (h : H) : Prop :=
  alt (-1) 2 ((p.pos h t).val - (w.site t).val : ℤ)

def Close (t : ℕ) (h : H) (m : ℤ) : Prop :=
  ∃ z : ℤ, -m ≤ z ∧ z ≤ m ∧ Geometry.same z ((p.pos h t).val - (w.site t).val : ℤ)

theorem eqChild (x y : Site) (b c : Bool) (e : step x b = step y c) :
    child x.val b.toNat = child y.val c.toNat := by
  have s := congrArg Fin.val e
  simp only [step] at s
  have f := congrArg (fun a : ℕ => (a : ℤ)) s
  unfold child
  simp only [Int.natCast_emod,Int.natCast_add,Int.natCast_mul] at f
  exact f

theorem bitNat (b : Bool) : bit b.toNat := by cases b <;> unfold bit <;> decide

omit [Fintype H] in
theorem aliasFar {t : ℕ} {h : H} (ne : p.pos h t ≠ w.site t)
    {b c : Bool} (e : step (p.pos h t) b = step (w.site t) c) :
    Far p w t h := by
  have f : ¬Geometry.same (p.pos h t).val (w.site t).val := by
    intro q; apply ne; apply Fin.ext
    unfold Geometry.same at q
    have := (p.pos h t).isLt; have := (w.site t).isLt; omega
  rcases aliasOnly (bitNat c) (bitNat b) f (eqChild _ _ _ _ e) with j|j
  · refine ⟨0,by decide,by decide,?_⟩;unfold Geometry.same at *;omega
  · refine ⟨1,by decide,by decide,?_⟩;unfold Geometry.same at *;omega

omit [Fintype H] in
theorem usedFar {t : ℕ} {h : H} (u : Used p w t h) : Far p w t h := by
  rcases u with ⟨ne,e|e|e⟩
  · rw [p.follows] at e; exact aliasFar p w ne e
  · rw [p.follows] at e; exact aliasFar p w ne e
  · exact aliasFar p w ne e

omit [Fintype H] in
theorem gapStep {t : ℕ} {h : H} {z : ℤ}
    (e : Geometry.same z ((p.pos h t).val - (w.site t).val : ℤ)) :
    Geometry.same (2*z+(p.dir h t).toNat-(w.dir t).toNat)
      ((p.pos h (t+1)).val - (w.site (t+1)).val : ℤ) := by
  rw [p.follows,w.follows]
  simp only [step,Geometry.same,Int.natCast_emod,Int.natCast_add,Int.natCast_mul] at *
  omega

omit [Fintype H] in
theorem closeStep {t : ℕ} {h : H} {m : ℤ} (e : Close p w t h m) :
    Close p w (t+1) h (2*m+1) := by
  obtain ⟨z,l,u,a⟩ := e
  have s := bitNat (p.dir h t);have r := bitNat (w.dir t)
  unfold bit at s r
  exact ⟨_,by omega,by omega,gapStep p w a⟩

omit [Fintype H] in
theorem afterFar {t : ℕ} {h : H} (e : Far p w t h) :
    Close p w (t+1) h 4 := by
  obtain ⟨x,l,u,a⟩ := e
  have s := bitNat (p.dir h t);have r := bitNat (w.dir t)
  unfold bit at s r
  have b := gapStep p w a
  refine ⟨2*x-1+(p.dir h t).toNat-(w.dir t).toNat,by omega,by omega,?_⟩
  unfold Geometry.same at *
  omega

omit [Fintype H] in
theorem closeNotFar {t : ℕ} {h : H} {m : ℤ} (e : Close p w t h m) (small : m ≤ 1022) :
    ¬Far p w t h := by
  obtain ⟨z,l,u,a⟩ := e
  exact altExclusion a (by omega) (by omega)

omit [Fintype H] in
theorem separated {t u : ℕ} {h : H} (a : Far p w t h) (b : Far p w u h)
    (lt : t < u) : t+4 < u := by
  have c := afterFar p w a
  have d := closeStep p w c
  have e := closeStep p w d
  have f := closeStep p w e
  have n1 : u ≠ t+1 := by rintro rfl;exact closeNotFar p w c (by decide) b
  have n2 : u ≠ t+2 := by rintro rfl;exact closeNotFar p w d (by decide) b
  have n3 : u ≠ t+3 := by rintro rfl;exact closeNotFar p w e (by decide) b
  have n4 : u ≠ t+4 := by rintro rfl;exact closeNotFar p w f (by decide) b
  omega

omit [Fintype H] in
theorem noTwo {i t u : ℕ} {h : H} (l : i ≤ t) (s : t < i+4)
    (m : i ≤ u) (v : u < i+4) (a : Used p w t h) (b : Used p w u h) : t=u := by
  have f := usedFar p w a
  have g := usedFar p w b
  have := separated p w f g
  have := separated p w g f
  omega

open scoped Classical

def flag (P : Prop) : ℕ := if P then 1 else 0

def labels (P : ℕ → H → Prop) (i k : ℕ) :=
  ∑ h : H, flag (∃ t ∈ range k, P (i+t) h)

theorem labelCount {P : ℕ → H → Prop}
    (sub : ∀ t h, P t h → Used p w t h) (i k : ℕ) (hk : k ≤ 4) :
    labels P i k = ∑ t ∈ range k, ∑ h : H, flag (P (i+t) h) := by
  unfold labels
  rw [sum_comm (s := range k)]
  apply sum_congr rfl
  intro h _
  by_cases e : ∃ t ∈ range k, P (i+t) h
  · rw [show flag _ = 1 from if_pos e]
    obtain ⟨t,ht,s⟩ := e
    rw [sum_eq_single_of_mem t ht]
    · exact (if_pos s).symm
    · intro u hu ne
      apply if_neg
      intro g
      have l := mem_range.mp ht
      have m := mem_range.mp hu
      have := noTwo p w (i:=i) (by omega) (by omega) (by omega) (by omega)
        (sub _ _ g) (sub _ _ s)
      omega
  · rw [show flag _ = 0 from if_neg e]
    symm; apply sum_eq_zero
    intro t ht
    exact if_neg (fun g => e ⟨t,ht,g⟩)

omit [Fintype H] in
theorem incomingEq (t : ℕ) (h : H) : p.incoming (w.cursor t) h =
    if p.pos h t = w.site t then 0 else if p.pos h (t+1) = step (w.site t) false ∨
        p.pos h (t+1) = step (w.site t) true then 1 else 0 := rfl

omit [Fintype H] in
theorem activationSplit (t : ℕ) (h : H) :
    flag (Used p w t h) = p.incoming (w.cursor t) h + flag (Extra p w t h) := by
  by_cases e : p.incoming (w.cursor t) h = 0
  · simp [Extra,e]
  · have a : Used p w t h ∧ p.incoming (w.cursor t) h = 1 := by
      rw [incomingEq] at e ⊢
      by_cases m : p.pos h t = w.site t
      · rw [if_pos m] at e; contradiction
      rw [if_neg m] at e ⊢
      by_cases g : p.pos h (t+1) = step (w.site t) false ∨ p.pos h (t+1) = step (w.site t) true
      · exact ⟨⟨m, g.imp_right Or.inl⟩,if_pos g⟩
      · rw [if_neg g] at e; contradiction
    simp [flag,Extra,a.1,a.2]

theorem blockLabels (i : ℕ) :
    labels (Used p w) i 4 = (∑ t ∈ range 4, added p.count advance (w.cursor (i+t))) +
      labels (Extra p w) i 4 := by
  rw [labelCount p w (fun _ _ e => e) _ _ (by decide),
      labelCount p w (fun _ _ e => e.1) _ _ (by decide)]
  simp only [activationSplit,p.increments,sum_add_distrib]

def charge (i : ℕ) : ℕ :=
  labels (Used p w) i 4 - min 1 (labels (Extra p w) i 4)

theorem blockBound (i : ℕ) :
    ∑ t ∈ range 4, added p.count advance (w.cursor (i+t)) ≤ charge p w i := by
  rw [charge,blockLabels];omega

theorem entrySum {n : ℕ} (i : ℕ) (f : Fin n → Bool)
    (agrees : ∀ j : Fin n, f j = w.dir (i+j.val)) :
    entries p.count advance n (w.cursor i) f =
      ∑ t ∈ range n, added p.count advance (w.cursor (i+t)) := by
  induction n generalizing i with
  | zero => simp [entries]
  | succ n ih =>
    rw [entries,sum_range_succ',agrees 0]
    have a : advance (w.cursor i) (w.dir (i+(0:Fin (n+1)).val)) = w.cursor (i+1) := by
      simp [w.next]
    rw [a,ih (i+1) _ (by intro j;rw [agrees];congr 1; simp;omega)]
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [show i+1+j=i+(j+1) by omega]

def Path.route (n : ℕ) : Route n := (w.site 0, fun i => w.dir i.val)

theorem incomingBound (k : ℕ) :
    activations p (w.route (4*k)) ≤ ∑ j ∈ range k, charge p w (4*j) := by
  have e := entrySum p w (n:=4*k) 0 (fun i => w.dir i.val) (by intro; simp)
  change entries p.count advance (4*k) (w.cursor 0) (fun i => w.dir i.val) ≤ _
  rw [e]
  simp only [Nat.zero_add]
  clear e
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ (n:=k),Nat.mul_succ,sum_range_add]
    exact Nat.add_le_add ih (blockBound p w (4*k))

def fromRoute {n : ℕ} (r : Route n) : Path :=
  let d := fun t => if h : t < n then r.2 ⟨t,h⟩ else false
  let s := Nat.rec (motive := fun _ => Site) r.1 (fun i x => step x (d i))
  ⟨s,d,fun _ => rfl⟩

theorem fromEq {n : ℕ} (r : Route n) : (fromRoute r).route n = r := by
  apply Prod.ext
  · rfl
  · funext i; simp [Path.route,fromRoute]

def bill (r : Route 44) := ∑ j ∈ range 11, charge p (fromRoute r) (4*j)

theorem actualBound (r : Route 44) : activations p r ≤ bill p r := by
  have e := incomingBound p (fromRoute r) 11
  change activations p ((fromRoute r).route 44) ≤ bill p r at e
  rwa [fromEq] at e

/-- The population account priced by distinct four-slot labels, with the
one-label discount in every word having a non-entering alias send. -/
def priced {v : ℚ} (hq : 0 < Fintype.card H) (y : Route 44 → ℚ)
    (hz : ∀ r, ¬full p r → y r = 0) (hs : ∑ r, y r ≤ v) : Account Site Cursor v :=
  actual p hq y (bill p) hz hs (fun r _ => actualBound p r)

omit [Fintype H] in
theorem noActivationFromCenter {t : ℕ} {h : H} (a : p.pos h t = w.site t) :
    ∀ n ≤ 4, ¬Far p w (t+n) h := by
  have c : Close p w t h 0 := ⟨0,le_rfl,le_rfl,by rw [a];simp [Geometry.same]⟩
  have d := closeStep p w c
  have e := closeStep p w d
  have f := closeStep p w e
  have g := closeStep p w f
  intro n hn
  interval_cases n
  · exact closeNotFar p w c (by decide)
  · exact closeNotFar p w d (by decide)
  · exact closeNotFar p w e (by decide)
  · exact closeNotFar p w f (by decide)
  · exact closeNotFar p w g (by decide)

theorem blockHalves (i : ℕ) :
    labels (Used p w) i 4 = labels (Used p w) i 2 + labels (Used p w) (i+2) 2 := by
  have v := labelCount p w (P:=Used p w) (fun _ _ e => e)
  rw [v _ _ (by decide),v _ _ (by decide),v _ _ (by decide),
      show 4=2+2 by decide,sum_range_add]
  simp only [Nat.add_assoc]

omit [Fintype H] in
/-- The discounted occurrence is precisely a send to the required sibling
with the actual visit two sites away from the target. -/
theorem extraSend {t : ℕ} {h : H} (e : Extra p w t h) :
    step (p.pos h t) (!(p.dir h t)) = step (w.site t) (!(w.dir t)) ∧
    Geometry.same (2-4*(w.dir t).toNat)
      ((p.pos h (t+1)).val - (w.site (t+1)).val : ℤ) := by
  rcases e with ⟨⟨ne,u⟩,a⟩
  rw [incomingEq,if_neg ne] at a
  have b : ¬ (p.pos h (t+1) = step (w.site t) false ∨ p.pos h (t+1) = step (w.site t) true) :=
    fun f => by rw [if_pos f] at a; contradiction
  have f : step (p.pos h t) (!(p.dir h t)) = step (w.site t) (!(w.dir t)) := by tauto
  refine ⟨f,?_⟩
  have d : p.dir h t ≠ w.dir t := by
    intro q
    rw [q] at f
    have m := childInjective (eqChild _ _ _ _ f)
    apply ne;apply Fin.ext
    have := (p.pos h t).isLt;have := (w.site t).isLt
    unfold Geometry.same at m;omega
  have m := eqChild _ _ _ _ f
  have g : p.dir h t = !(w.dir t) := by cases h1 : p.dir h t <;> cases h2 : w.dir t <;> simp_all
  have k : ((!p.dir h t).toNat : ℤ) = 1 - (!w.dir t).toNat := by rw [g];cases w.dir t <;> decide
  rw [k] at m
  have l := (otherParent (bitNat (!(w.dir t)))).mp m
  have u : Geometry.same (1024+(!w.dir t).toNat) ((p.pos h t).val - (w.site t).val : ℤ) := by
    unfold Geometry.same at l ⊢;omega
  have z := gapStep p w u
  rw [g] at z
  unfold Geometry.same at z ⊢
  rw [←z]
  cases w.dir t <;> decide

theorem chargeExact (i : ℕ) : charge p w i =
    labels (Used p w) i 2 + labels (Used p w) (i+2) 2 -
      min 1 (labels (Extra p w) i 4) := by
  rw [charge,blockHalves]

#print axioms actualBound
#print axioms priced
#print axioms extraSend
end

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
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
