import Uniform2754ChainOrderedProofFinalDraw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

variable {a : Path} {f : FrameOf} {t g i y : ℕ} {bitX : Bool}

theorem beforeEdge {z₀ : ℕ} (limz : z₀ ≤ 2^g) (a0 : f.atSite g (a.site (t+g)) (↑(1024+z₀ : ℕ)))
    (l : i < g) (u : g ≤ 8)
    (e : f.atSite (i+1) (_root_.Short2755.Primary.RootGame.Alias29.step (a.site (t+i)) bitX) (↑y))
    (lo : 2^(i+1) ≤ y) (hi : y < 2^(i+2)) : False := by
  have m : 2^g ≤ 256 := (Nat.pow_le_pow_right (by decide : 0<2) u).trans (by decide)
  have actual : ∃ z : ℕ, z ≤ 2^(i+2) ∧
      f.atSite (i+1) (a.site (t+(i+1))) (↑z) := by
    rw [←Nat.add_assoc,a.follows]
    have pos : 0 < y := lt_of_lt_of_le (by positivity) lo
    by_cases h : a.dir (t+i)=bitX
    · rw [h]
      exact ⟨y,hi.le,e⟩
    cases q : f.reverse <;> cases v : a.dir (t+i) <;> cases bitX <;>
      simp [v] at h
    all_goals
      simp [FrameOf.atSite,Geometry.same,orient,q,_root_.Short2755.Primary.RootGame.Alias29.step] at e
      first
      | refine ⟨y+1,by omega,?_⟩
        simp [FrameOf.atSite,Geometry.same,orient,q,_root_.Short2755.Primary.RootGame.Alias29.step] <;> omega
      | refine ⟨y-1,by omega,?_⟩
        simp [FrameOf.atSite,Geometry.same,orient,q,_root_.Short2755.Primary.RootGame.Alias29.step] <;> omega
  obtain ⟨z,hz,r⟩ := actual
  let n := g-(i+1)
  have pn : i+1+n=g := by unfold n; omega
  have b := landing (y:=1024+z₀) (n:=n) r (by rw [Nat.add_assoc t,pn]; exact a0) (by omega)
  have v := (index f a (t+(i+1)) n).isLt
  have lim := Nat.mul_le_mul_right (2^n) hz
  rw [←pow_add,show i+2+n=g+1 by omega,pow_succ] at lim
  have s := Nat.pow_le_pow_right (by decide : 0<2) (show n ≤ g by omega)
  rw [Nat.mod_eq_of_lt (by omega)] at b
  omega
theorem afterEdge {z₀ : ℕ} (limz : z₀ < 2^g) (a0 : f.atSite g (a.site (t+g)) (↑(1024+z₀ : ℕ)))
    (l : g ≤ i) (u : i < 9)
    (e : f.atSite (i+1) (_root_.Short2755.Primary.RootGame.Alias29.step (a.site (t+i)) bitX) (↑y))
    (hi : y < 2^(i+2)) (lo : 2^(i+1) ≤ y) : False := by
  let n := i-g
  have pn : g+n=i := Nat.add_sub_of_le l
  have z := flight a0 n
  rw [Nat.add_assoc t,pn] at z
  have eq := f.stepSite z (f.turnBit bitX)
  rw [unturn] at eq
  have q := eq.symm.trans e
  let k := encode n (turned f a (t+g) n)
  let b := (f.turnBit bitX).toNat
  change (2*(((1024+z₀)*2^n+k:ℕ):ℤ) + (b:ℤ))%2049 = (y:ℤ)%2049 at q
  have bh : b ≤ 1 := by unfold b; cases f.turnBit bitX <;> decide
  have kh : k < 2^n := (index f a (t+g) n).isLt
  have limit : 2^(i+1) ≤ 512 :=
    (Nat.pow_le_pow_right (by decide : 0<2) u).trans (by decide)
  have nn := Nat.pow_le_pow_right (by decide : 0<2) (show n ≤ i by omega)
  rw [pow_succ] at limit
  rw [pow_succ,pow_succ] at hi
  rw [pow_succ] at lo
  have zz := Nat.mul_le_mul_right (2^n) (show z₀+1 ≤ 2^g by omega)
  rw [Nat.add_mul,one_mul,←pow_add,pn] at zz
  have w : 2*(((1024+z₀)*2^n+k:ℕ):ℤ) + (b:ℤ) =
      2*((z₀*2^n:ℕ):ℤ) - ((2^n:ℕ):ℤ) + 2*k + b + ((2^n:ℕ):ℤ)*2049 := by
    push_cast
    ring
  rw [w,Int.add_mul_emod_self_right] at q
  clear w
  generalize z₀*2^n=zj at zz q
  exact different (by omega) (by omega) q

#print axioms beforeEdge
#print axioms afterEdge

variable {p : Fin 44} {w : Ticket}

theorem farOutside (base : (firstFrame k x p.val).atSite 0 (a.site (p.val+1)) 0)
    (l : p.val < t) (u : t-p.val≤9) (d : Bool)
    (hit : inside (firstFrame k x p.val) (t-p.val) (move (a.site t) d)) : False := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show p.val+1+i-p.val=i+1 by omega] at hit u
  obtain ⟨y,lo,hi,q⟩ := hit
  obtain ⟨z,zl,f⟩ := otherCone base i
  have e := (firstFrame k x p.val).stepSite f ((firstFrame k x p.val).turnBit d)
  rw [unturn] at e
  have b : ((firstFrame k x p.val).turnBit d).toNat ≤ 1 := by
    cases (firstFrame k x p.val).turnBit d <;> decide
  have full := Nat.pow_le_pow_right (by decide : 0<2) (show i+2≤11 by omega)
  change 2^(i+2) ≤ 2048 at full
  rw [pow_succ,pow_succ] at full
  rw [pow_succ] at lo
  exact different (by omega) (by omega) (e.symm.trans q)

theorem critical (z : ℕ) (small : z ≤ 2^g) (u : g ≤ 8)
    (start : (firstFrame k x p.val).atSite g (a.site (p.val+1+g)) (↑(1024+z:ℕ)))
    (l : p.val < t) (last : t-p.val≤9) (d : Bool)
    (hit : inside (firstFrame k x p.val) (t-p.val) (move (a.site t) d)) :
    p.val+1+g ≤ t ∧ z=2^g := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [show p.val+1+i-p.val=i+1 by omega] at hit last
  obtain ⟨y,lo,hi,q⟩ := hit
  by_cases early : i<g
  · exact (beforeEdge small start early u q lo hi).elim
  refine ⟨by omega,?_⟩
  by_contra ne
  exact afterEdge (lt_of_le_of_ne small ne) start (by omega) (by omega) q hi lo

theorem alignedEdge (start : (firstFrame k x p.val).atSite g ((Event.path k w).site (p.val+1+g)) (1024+size g))
    (into : Event.turn w (p.val+1+g) ≠ (firstFrame k x p.val).turnBit false)
    (after : p.val+1+g<t) :
    (carry k x p g w).site t=(Event.path k w).site t := by
  let f := firstFrame k x p.val
  have e : Event.turn w (p.val+1+g) = f.turnBit true := by
    change Event.turn w (p.val+1+g) ≠ f.turnBit false at into
    cases h : f.reverse <;> cases u : Event.turn w (p.val+1+g) <;>
      simp [h,FrameOf.turnBit,u] at into ⊢
  have b : (!(f.turnBit (Event.turn w (p.val+1+g))))=false := by rw [e,unturn];rfl
  unfold f at b
  rw [carry,b]
  exact exchange _ false start e after

theorem copyChild (start : (firstFrame k x p.val).atSite g ((Event.path k w).site (p.val+1+g)) (1024+size g))
    (u : g≤8) (l : p.val<t) (last : t-p.val≤9)
    (hit : inside (firstFrame k x p.val) (t-p.val) ((Event.path k w).site (t+1))) :
    (carry k x p g w).site (t+1)=(Event.path k w).site (t+1) := by
  have root : (firstFrame k x p.val).atSite g ((Event.path k w).site (p.val+1+g))
      (↑(1024+2^g:ℕ)) := by push_cast;exact start
  have after := (critical _ le_rfl u root l last _
    (by rw [Path.follows] at hit; exact hit : inside (firstFrame k x p.val) (t-p.val)
      (move ((Event.path k w).site t) ((Event.path k w).dir t)))).1
  apply alignedEdge start _ (by omega)
  intro out
  have eq : (mask k x p g w).site (t+1) = (Event.path k w).site (t+1) :=
    exchange _ true start out (by omega)
  rw [←eq,Path.follows] at hit
  exact farOutside (maskSite _ _ _ _ _) l last _ hit

theorem copySend (start : (firstFrame k x p.val).atSite g ((Event.path k w).site (p.val+1+g)) (1024+size g))
    (u : g≤8) (l : p.val<t) (last : t-p.val≤9)
    (hit : inside (firstFrame k x p.val) (t-p.val) (nextSite (Event.path k w) t)) :
    nextSite (carry k x p g w) t=nextSite (Event.path k w) t := by
  have root : (firstFrame k x p.val).atSite g ((Event.path k w).site (p.val+1+g))
      (↑(1024+2^g:ℕ)) := by push_cast;exact start
  have after := (critical _ le_rfl u root l last _ hit).1
  rcases after.eq_or_lt with eq|later
  · subst t
    rw [show p.val+1+g-p.val=g+1 by omega] at hit
    exact (commonSend (w,w) u start hit).2.symm
  have into : Event.turn w (p.val+1+g) ≠ (firstFrame k x p.val).turnBit false := by
    intro out
    have eq : (mask k x p g w).site t = (Event.path k w).site t := exchange _ true start out later
    unfold nextSite at hit
    rw [←eq] at hit
    exact farOutside (maskSite _ _ _ _ _) l last _ hit
  rw [nextSite,nextSite,alignedEdge start into later,carryDir _ _ _ _ _ later.le,if_neg later.ne']
  rfl
#print axioms copyChild
#print axioms copySend

def shadowEnd (k : Fin 3) (x : Ticket) (p : Fin 44) (g : ℕ) (w : Ticket) :=
  endAt (carry k x p g w) (Event.terminal k w).word

structure Echo (A B E : End) (P : Prop) : Prop where
  rank : B.word=A.word
  mid : A.mid=E.opp → P ∧ B.mid=E.opp
  opp : A.opp=E.opp → P ∧ B.opp=E.opp
  leaf : ∀ s, Pair E.mid s ∨ Pair E.opp s → A.leaf=s → P ∧ B.leaf=s
  sib : ∀ s, Pair E.mid s ∨ Pair E.opp s → A.sib=s → P ∧ B.sib=s

variable {A B E : End} {P : Prop}

theorem Echo.r (e : Echo A B E P) (h : GuardR A E) : P ∧ GuardR B E := by
  rcases h with z|⟨z,u⟩
  · exact ⟨(e.mid z).1,.inl (e.mid z).2⟩
  exact ⟨(e.opp z).1,.inr ⟨(e.opp z).2,by rw [e.rank];exact u⟩⟩

theorem Echo.s (e : Echo A B E P) (h : GuardS A E) : P ∧ GuardS B E := by
  have pair : Pair E.mid E.sib ∨ Pair E.opp E.sib := .inl (pairStep ..)
  rcases h with z|⟨z,u⟩
  · exact ⟨(e.leaf _ pair z).1,.inl (e.leaf _ pair z).2⟩
  exact ⟨(e.sib _ pair z).1,.inr ⟨(e.sib _ pair z).2,by rw [e.rank];exact u⟩⟩

theorem Echo.target (e : Echo A B E P) (h : GuardT A E) : P ∧ GuardT B E := by
  have pair : Pair E.mid E.leaf ∨ Pair E.opp E.leaf := .inl (pairStep ..)
  unfold GuardT at *
  rw [e.rank]
  rcases h with ⟨z,u⟩|⟨z,u⟩
  · exact ⟨(e.leaf _ pair z).1,.inl ⟨(e.leaf _ pair z).2,u⟩⟩
  exact ⟨(e.sib _ pair z).1,.inr ⟨(e.sib _ pair z).2,u⟩⟩

theorem Echo.alt (e : Echo A B E P) (d : Bool) (h : GuardX A E d) : P ∧ GuardX B E d := by
  have pair : Pair E.mid (_root_.Short2755.Primary.RootGame.Alias29.step E.opp d) ∨ Pair E.opp (_root_.Short2755.Primary.RootGame.Alias29.step E.opp d) := .inr (pairStep ..)
  have q : A.leaf=_root_.Short2755.Primary.RootGame.Alias29.step E.opp d ∨ A.sib=_root_.Short2755.Primary.RootGame.Alias29.step E.opp d := by
    unfold GuardX Pair at h
    cases z : A.v <;> simp [End.leaf,End.sib,z] <;> grind
  rcases q with g|g
  · obtain ⟨p,z⟩ := e.leaf _ pair g
    refine ⟨p,?_⟩
    unfold GuardX
    rw [←z]
    exact pairStep ..
  obtain ⟨p,z⟩ := e.sib _ pair g
  refine ⟨p,?_⟩
  unfold GuardX
  rw [←z]
  exact pairStep ..

theorem echoSite {z : ℕ} (small : z ≤ 2^g) (u : g ≤ 8)
    (start : (firstFrame k x p.val).atSite g ((Event.path k w).site (p.val+1+g)) (↑(1024+z:ℕ)))
    (l : p.val<t) (last : t-p.val≤9) (s : Site) (insideS : inside (firstFrame k x p.val) (t-p.val) s)
    (hit : (Event.path k w).site (t+1)=s) :
    z=2^g ∧ (carry k x p g w).site (t+1)=s := by
  subst s
  have d := insideS
  rw [Path.follows] at d
  have eq := (critical _ small u start l last _ d).2
  subst z
  exact ⟨rfl,copyChild (by push_cast at start;exact start) u l last insideS⟩

theorem echoSend {z : ℕ} (small : z ≤ 2^g) (u : g ≤ 8)
    (start : (firstFrame k x p.val).atSite g ((Event.path k w).site (p.val+1+g)) (↑(1024+z:ℕ)))
    (l : p.val<t) (last : t-p.val≤9) (s : Site) (insideS : inside (firstFrame k x p.val) (t-p.val) s)
    (hit : nextSite (Event.path k w) t=s) :
    z=2^g ∧ nextSite (carry k x p g w) t=s := by
  subst s
  have eq := (critical _ small u start l last _ insideS).2
  subst z
  exact ⟨rfl,copySend (by push_cast at start;exact start) u l last insideS⟩

theorem shadowEcho {z : ℕ} (small : z ≤ 2^g) (u : g ≤ 8) (lo : 36 ≤ p.val)
    (start : (firstFrame k x p.val).atSite g ((Event.path k w).site (p.val+1+g)) (↑(1024+z:ℕ)))
    (c : Col) :
    Echo (Event.terminal k w) (shadowEnd k x p g w)
      (PhysicalRanks.realize ((Event.path k x).site 44) c) (z=2^g) := by
  let E := PhysicalRanks.realize ((Event.path k x).site 44) c
  let Q := firstFrame k x p.val
  have base : inside Q (44-(p.val+1)) ((Event.path k x).site 44) := by
    have m := cone (anchor k x p.val) (44-(p.val+1))
    rw [Nat.add_sub_of_le p.isLt] at m
    exact m
  have mid : inside Q (44-p.val) E.mid := by
    rw [show 44-p.val=44-(p.val+1)+1 by omega];exact insideMore base _
  have opp : inside Q (44-p.val) E.opp := by
    rw [show 44-p.val=44-(p.val+1)+1 by omega];exact insideMore base _
  have any (s : Site) (h : Pair E.mid s ∨ Pair E.opp s) : inside Q (45-p.val) s := by
    rw [show 45-p.val=44-p.val+1 by omega]
    rcases h with (rfl|rfl)|(rfl|rfl)
    · exact insideMore mid _
    · exact insideMore mid _
    · exact insideMore opp _
    exact insideMore opp _
  have midEq (a : Path) (word : GuardWord) : (endAt a word).mid=a.site 45 :=
    (a.follows 44).symm
  have leafEq (a : Path) (word : GuardWord) : (endAt a word).leaf=a.site 46 := by
    rw [End.leaf,midEq,a.follows 45];rfl
  have sibEq (a : Path) (word : GuardWord) : (endAt a word).sib=nextSite a 45 := by
    rw [End.sib,midEq];rfl
  have same : Event.terminal k w=endAt (Event.path k w) (Event.terminal k w).word := rfl
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro e
    rw [same,midEq] at e
    rw [shadowEnd,midEq]
    exact echoSite small u start p.isLt (by omega) _ opp e
  · intro e
    exact echoSend small u start p.isLt (by omega) _ opp e
  · intro s hs e
    rw [same,leafEq] at e
    rw [shadowEnd,leafEq]
    exact echoSite small u start (show p.val<45 by omega) (by omega) _ (any _ hs) e
  intro s hs e
  rw [same,sibEq] at e
  rw [shadowEnd,sibEq]
  exact echoSend small u start (show p.val<45 by omega) (by omega) _ (any _ hs) e
#print axioms shadowEcho

theorem Echo.relabel (e : Echo A B E P) {Q : Prop} (q : P → Q) :
    Echo A B E Q := by
  exact ⟨e.rank,fun h => And.imp q id (e.mid h),fun h => And.imp q id (e.opp h),
    fun s hs h => And.imp q id (e.leaf s hs h),fun s hs h => And.imp q id (e.sib s hs h)⟩

theorem markedEcho (v : Population k n p.val x) (e : realization k x p.val (span p.val) b xs)
    (lo : 36 ≤ p.val) {z : Cover.Mark (Fin n)} (stop : xs.getLast?=some z)
    {r : Ticket} (past : SamePast k p.val x r) (c : Col)
    (i : Fin n) (m : i ∈ owners xs) (hw : w ∈ batchOf (marked v xs i)) :
    Echo (Event.terminal k w) (shadowEnd k r p (heads xs i).i w)
      (PhysicalRanks.realize ((Event.path k r).site 44) c) (heads xs i=z) := by
  let a := heads xs i
  obtain ⟨mem,key,_⟩ := headSpec i m
  have bound := (Cover.Band.Trail.after _ e _ mem).1.1
  obtain ⟨lower,upper,_⟩ := (Cover.Band.Trail.after _ e _ mem).1.2
  have nat : (a.x.toNat:ℤ)=a.x := Int.toNat_of_nonneg lower
  have top : a.x.toNat ≤ 2^a.i := by
    have u : (a.x.toNat:ℤ)≤(2:ℤ)^a.i := by rw [nat];exact upper
    exact_mod_cast u
  have sizeBound : a.i ≤ 8 := by
    change a.i < min 11 (45-p.val) at bound
    omega
  have start : (firstFrame k r p.val).atSite a.i ((Event.path k w).site (p.val+1+a.i)) (↑(1024+a.x.toNat:ℕ)) := by
    rw [pastFrame past,Nat.cast_add,nat]
    exact labelPoint v i m w hw
  refine (shadowEcho top sizeBound lo start c).relabel ?_
  intro eq
  have same : a.x=size a.i := by
    rw [←nat,eq]
    simp [size]
  exact Option.some.inj (((endMark e a mem).mp same).symm.trans stop)
#print axioms markedEcho
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Paired
variable {p : Fin 44} {d : ℕ} {S : Finset Ticket}

def columnAt (k : Fin 3) (w : Ticket) : Col := (draw k w).2.2.1
def closedAt (k : Fin 3) (d : ℕ) (S : Finset Ticket) :=
  ∀ w ∈ S,∀ c : Col,(44<d → c.1=(columnAt k w).1) → finishColumn k w c ∈ S
def separates (k : Fin 3) (d : ℕ) (F : Ticket → Col) :=
  ∀ w z, F w=F z → (44<d ∨ (columnAt k w).1=(columnAt k z).1) ∧
      (columnAt k w).2=(columnAt k z).2

theorem columnRestore (a b : Ticket) (c e : Col) (eq : finishColumn k a c=finishColumn k b e)
    (col : columnAt k a=columnAt k b) : a=b := by
  have h := congrArg (draw k) eq
  rw [finishDraw,finishDraw] at h
  simp only [Prod.mk.injEq] at h
  apply (draw k).injective
  exact Prod.ext h.1 (Prod.ext h.2.1 (Prod.ext col h.2.2.2))

theorem inspectColumn {T : Finset Ticket} (F : Ticket → Col) (sep : separates k d F)
    (closed : closedAt k d S) (sub : T ⊆ S) (same : ∀ w ∈ T,∀ z ∈ T,F w=F z) :
    (T.card:ℚ) ≤ (S.card:ℚ)*2^(d-44)/Fintype.card Col := by
  by_cases late : 44<d
  · let f := fun a : Ticket × (Bool × PhysicalRanks.Rank) =>
      finishColumn k a.1 ((columnAt k a.1).1,a.2)
    have h : (T ×ˢ (univ : Finset (Bool × PhysicalRanks.Rank))).card ≤ S.card := by
      apply card_le_card_of_injOn f
      · intro a ha
        exact closed a.1 (sub (mem_product.mp ha).1) _ (fun _ => rfl)
      intro a ha b hb eq
      have q := congrArg (draw k) eq
      simp only [f,finishDraw,Prod.mk.injEq] at q
      refine Prod.ext (columnRestore _ _ _ _ eq ?_) q.2.2.1.2
      exact Prod.ext q.2.2.1.1 (sep a.1 b.1 (same _ (mem_product.mp ha).1 _ (mem_product.mp hb).1)).2
    rw [card_product,card_univ] at h
    have p : (2:ℚ) ≤ 2^(d-44) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) (by omega : 1 ≤ d-44)
    apply (le_div_iff₀ (by positivity)).mpr
    refine le_trans ?_ (mul_le_mul_of_nonneg_left p (Nat.cast_nonneg _))
    change (T.card:ℚ)*Fintype.card (Bool × Bool × PhysicalRanks.Rank) ≤ _
    rw [Fintype.card_prod,Fintype.card_bool]
    exact_mod_cast (show T.card*(2*Fintype.card (Bool × PhysicalRanks.Rank)) ≤ S.card*2 by
      rw [mul_left_comm,mul_comm S.card]; exact Nat.mul_le_mul_left _ h)
  have h : (T ×ˢ (univ : Finset Col)).card ≤ S.card := by
    apply card_le_card_of_injOn (fun a : Ticket × Col => finishColumn k a.1 a.2)
    · intro a ha
      exact closed _ (sub (mem_product.mp ha).1) _ fun l => (late l).elim
    intro a ha b hb eq
    have q := congrArg (draw k) eq
    simp only [finishDraw,Prod.mk.injEq] at q
    have t := sep a.1 b.1 (same _ (mem_product.mp ha).1 _ (mem_product.mp hb).1)
    exact Prod.ext (columnRestore _ _ _ _ eq (Prod.ext (t.1.resolve_left late) t.2)) q.2.2.1
  rw [card_product,card_univ] at h
  rw [show d-44=0 by omega,pow_zero,mul_one]
  apply (le_div_iff₀ (by positivity)).mpr
  exact_mod_cast h
#print axioms inspectColumn
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
