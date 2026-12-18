import Uniform2754ChainOrderedProofReceipt
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

variable {p : Fin 44} {g t r : ℕ}

def travel (s : Site) (u : ℕ → Bool) : Path :=
  ⟨Nat.rec (motive:=fun _ => Site) s (fun i z => move z (u i)),u,fun _ => rfl⟩

def walk (k : Fin 3) (x : Ticket) (j g : ℕ) (old bit : Bool) (a : Path) :=
  let w := Event.path k x
  let f := firstFrame k x j
  travel (w.site 0) (fun r =>
    if r < j then w.dir r else if r = j then (if old then !(w.dir r) else w.dir r)
    else if r < j+1+g then f.turnBit old else if r=j+1+g then f.turnBit bit else a.dir r)

theorem walking (a : Path) (old bit : Bool) (le : t ≤ g) :
    (firstFrame k x j).atSite t
      ((walk k x j g old bit a).site (j+1+t)) (size t - old.toNat) := by
  let w := Event.path k x
  let f := firstFrame k x j
  let u := walk k x j g old bit a
  have base (r : ℕ) (h : r ≤ j) : u.site r=w.site r := by
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [u.follows,w.follows,ih (by omega)]
      exact congrArg _ (show u.dir r=w.dir r by simp [u,walk,travel,w,show r < j by omega])
  induction t with
  | zero =>
    change f.atSite 0 (u.site (j+1)) _
    rw [u.follows,base j le_rfl]
    have dir : u.dir j=if old then !(w.dir j) else w.dir j := by simp [u,walk,travel,w]
    rw [dir]
    cases old
    · simp only [Bool.false_eq_true,if_false,Bool.toNat_false,Nat.cast_zero,sub_zero]
      rw [←w.follows]
      exact anchor k x j
    · simp only [if_true,Bool.toNat_true,Nat.cast_one,show size 0=1 by rfl,sub_self]
      exact f.zeroSite
  | succ t ih =>
    have e := f.stepSite (ih (by omega)) old
    change f.atSite (t+1) (u.site (j+1+(t+1))) _
    rw [←Nat.add_assoc,u.follows,show u.dir (j+1+t) = f.turnBit old by
      simp [u,walk,travel,f,show ¬j+1+t < j by omega,show j+1+t≠j by omega,
        show j+1+t<j+1+g by omega],size_succ]
    convert e using 1
    ring

theorem exchange (a : Path) (old : Bool)
    (start : (firstFrame k x j).atSite g (a.site (j+1+g)) (1024+size g))
    (out : a.dir (j+1+g)=(firstFrame k x j).turnBit (!old))
    (after : j+1+g < t) :
    (walk k x j g old old a).site t = a.site t := by
  let f := firstFrame k x j
  let u := walk k x j g old old a
  have close : u.site (j+1+g+1)=a.site (j+1+g+1) := by
    rw [u.follows,a.follows,out]
    have dir : u.dir (j+1+g)=f.turnBit old := by
      simp [u,walk,travel,f,show ¬j+1+g < j by omega,show j+1+g≠j by omega]
    rw [dir]
    have m := f.stepSite (walking (j:=j) (k:=k) (x:=x) a old old (le_refl g)) old
    have n := f.stepSite start (!old)
    refine samePoint m ?_
    unfold FrameOf.atSite Geometry.same at n ⊢
    refine Eq.trans n ?_
    cases old <;> simp <;> omega
  obtain ⟨d,eq⟩ := Nat.exists_eq_add_of_le (show j+1+g+1 ≤ t by omega)
  subst t
  clear after
  induction d with
  | zero => exact close
  | succ d ih =>
    rw [←Nat.add_assoc,u.follows,a.follows,ih]
    congr 1
    simp [u,walk,travel,show ¬j+1+g+1+d < j by omega,show j+1+g+1+d≠j by omega,
      show ¬j+1+g+1+d < j+1+g by omega,show j+1+g+1+d≠j+1+g by omega]
#print axioms exchange
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Partial.Flex
variable {p : Fin 44} {a : Path} {g t : ℕ}

theorem otherCone (at0 : (firstFrame k x p.val).atSite 0 (a.site (p.val+1)) 0) (i : ℕ) :
    ∃ z : ℕ, z < 2^i ∧ (firstFrame k x p.val).atSite i (a.site (p.val+1+i)) z := by
  have key : (firstFrame k x p.val).atSite 0 (a.site (p.val+1)) (↑(0:ℕ)) := by simpa using at0
  refine ⟨_,Reentry.small i (turned (firstFrame k x p.val) a (p.val+1) i),?_⟩
  simpa only [Nat.zero_add,Nat.zero_mul] using flight key i

theorem otherStart (lo : 32 ≤ p.val) (hi : p.val ≤ 35)
    (at0 : (firstFrame k x p.val).atSite 0 (a.site (p.val+1)) 0) :
    a.site 36 ≠ (Event.path k x).site 36 := by
  intro same
  let d := 36-(p.val+1)
  have eq : p.val+1+d=36 := by unfold d;omega
  have e := Nat.pow_le_pow_right (by decide : 0<2) (show d+1 ≤ 4 by omega)
  change 2^(d+1) ≤ 16 at e
  obtain ⟨z,hz,b⟩ := otherCone at0 d
  obtain ⟨y,l,h,c⟩ := cone (anchor k x p.val) d
  rw [eq,same] at b
  rw [eq] at c
  exact different (by omega) (by omega) (b.symm.trans c)

theorem otherDate (lo : 32 ≤ p.val) (hi : p.val ≤ 35)
    (at0 : (firstFrame k x p.val).atSite 0 (a.site (p.val+1)) 0)
    (demand : Demand8 (Event.path k x) t (a.site t)) :
    p.val+1+min (43-p.val) 10 ≤ t := by
  have age : p.val+1 ≤ t := by
    rcases demand with q|⟨q,_⟩|⟨_,d,l,_,r,_,_,q⟩
    · omega
    · omega
    simp only [Reentry.Partial.letter,Prod.mk.injEq] at q;omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le age
  by_contra! bad
  have u := Nat.pow_le_pow_right (by decide : 0<2) (show d+1 ≤ 10 by omega)
  change 2^(d+1) ≤ 1024 at u
  obtain ⟨z,hz,b⟩ := otherCone at0 d
  have impossible (y : ℕ) (yl : 2^d ≤ y) (yh : y ≤ 2^(d+1))
      (q : (firstFrame k x p.val).atSite d (a.site (p.val+1+d)) (↑(1024+y:ℕ))) : False :=
    different (by omega) (by omega) (b.symm.trans q)
  rcases demand with q|⟨_,_,r,q⟩|⟨_,l,m,_,z',zl,zh,q⟩
  · omega
  · obtain ⟨y,r,s,f⟩ := sourceCone (a:=a) (g:=d) (anchor k x p.val) r q
    exact impossible y r s f
  simp only [Reentry.Partial.letter,Prod.mk.injEq] at q
  have q1 : p.val+1+(36+l.val-(p.val+1))=36+l.val := by omega
  have w : (siblingFrame (Event.path k x) (p.val+1+(36+l.val-(p.val+1)))).atSite m
         (a.site (p.val+1+d)) (1024+z') := by
    rw [q1,q.2]
    exact atTarget ..
  obtain ⟨y,r,s,f⟩ := lateCone (anchor k x p.val) _ _ z' _ w zl (by have := size_pos m;omega)
  rw [show 36+l.val-(p.val+1)+1+m=d by omega] at r s f
  exact impossible y r s f
#print axioms otherDate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Partial.Flex
variable {p : Fin 44} {g : ℕ} {H : Ticket → Prop}

def mask (k : Fin 3) (x : Ticket) (p : Fin 44) (g : ℕ) (y : Ticket) :=
  walk k x p.val g true true (Event.path k y)

theorem maskSite (p : Fin 44) (k : Fin 3) (x y : Ticket) (g : ℕ) :
    (firstFrame k x p.val).atSite 0 ((mask k x p g y).site (p.val+1)) 0 := by
  simpa only [mask,Nat.add_zero, size,pow_zero,Bool.toNat_true,Nat.cast_one,sub_self]
    using walking (j:=p.val) (k:=k) (x:=x) (Event.path k y) true true (Nat.zero_le g)

theorem lateTurn {t : ℕ} (h : p.val+1+g < t) (y : Ticket) :
    (mask k x p g y).dir t=(Event.path k y).dir t := by
  simp [mask,walk,travel,show ¬t<p.val by omega,show t≠p.val by omega,show ¬t<p.val+1+g by omega,
    show t≠p.val+1+g by omega]

theorem fixedLater {P : Ticket → Path} {U T : Finset Ticket} {d t : ℕ} {M : ℚ}
    (q : Sparse P blank U d M) (sub : T ⊆ U)
    (dt : d ≤ t) (early : t ≤ 44) (age : t-d ≤ 11)
    (start : ∀ x ∈ U, ∀ y ∈ U, (P x).site d=(P y).site d)
    (finish : ∀ x ∈ T, ∀ y ∈ T, (P x).site t=(P y).site t) :
    Sparse P blank T t (M*(1/2^(t-d))) := by
  intro V v e
  rw [mul_one_div,le_div_iff₀ (by positivity),mul_assoc,←pow_add,show 44-t+(t-d)=44-d by omega]
  apply q V (v.trans sub)
  intro x hx y hy
  refine ⟨rfl,fun i l u => ?_⟩
  by_cases hi : t ≤ i
  · exact (e x hx y hy).2 i hi u
  have sites := start x (sub (v hx)) y (sub (v hy))
  have stop := finish x (v hx) y (v hy)
  have sameBits : read (P x) d (t-d) = read (P y) d (t-d) := by
    apply faithful
    rw [←Nat.add_sub_of_le dt] at stop
    have m := congrArg Fin.val stop
    rw [position,position,sites] at m
    have h := Reentry.small (t-d) (read (P x) d (t-d))
    have g := Reentry.small (t-d) (read (P y) d (t-d))
    have z := Nat.pow_le_pow_right (by decide : 0<2) age
    norm_num at z
    omega
  have r := congrFun sameBits ⟨i-d,by omega⟩
  simp only [read,Nat.add_sub_of_le l] at r
  exact r

theorem oldInput (lo : 32 ≤ p.val) (hi : p.val ≤ 35)
    (early : g ≤ 8) (pre : p.val+1+g < 44)
    (stable : Exposed k (p.val+1+g+1) H) :
    Input (mask k x p g) (Event.path k x) (batchOf H) .pending
      (fun b => if b then ((batchOf H).card:ℚ)*(1/2^(min (43-p.val) 10-(g+1)))
                 else ((batchOf H).card:ℚ)) := by
  apply Cold8.input _ le_rfl
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (by positivity),
    fun y _ => otherStart lo hi (maskSite _ _ _ _ _),?_⟩
  intro t s req T hs same
  rcases T.eq_empty_or_nonempty with rfl|⟨y,hy⟩
  · intro V e _
    rw [subset_empty.mp e,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (by positivity)
  have endt : t ≤ 44 := by rcases req with rfl|⟨_,q,_⟩|⟨q,_⟩ <;> omega
  have bound := otherDate lo hi (maskSite p k x y g) (t:=t) (by rw [same y hy];exact req)
  let d := p.val+1+g+1
  have dt : d ≤ t := by unfold d;omega
  have q : Sparse (mask k x p g) blank (batchOf H) d ((batchOf H).card:ℚ) := by
    intro V v e
    apply sparsity stable V v
    intro a ha b hb
    refine ⟨rfl,fun i l u => ?_⟩
    have m := (e a ha b hb).2 i l u
    rw [lateTurn (show p.val+1+g < i by omega),lateTurn (show p.val+1+g < i by omega)] at m
    exact m
  have site (a : Ticket) : (firstFrame k x p.val).atSite (g+1)
      ((mask k x p g a).site d) (2*(size g-Bool.toNat true)+Bool.toNat true) := by
    unfold d
    rw [Path.follows,show (mask k x p g a).dir (p.val+1+g)=(firstFrame k x p.val).turnBit true by
      simp [mask,walk,travel,show ¬p.val+1+g<p.val by omega,show p.val+1+g≠p.val by omega]]
    exact (firstFrame k x p.val).stepSite (walking (j:=p.val) (k:=k) (x:=x)
      (Event.path k a) true true (le_refl g)) true
  refine sparseMono _ (fixedLater q hs dt endt (by unfold d;omega)
    (fun a _ b _ => samePoint (site a) (site b))
    (fun a ha b hb => (same a ha).trans (same b hb).symm)) (Subset.refl _) ?_
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_right₀
    (by norm_num) (by unfold d;omega))
#print axioms oldInput
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Partial.Flex

theorem centerInput {X : Type} {P : X → Path} {w : Path} {U : Finset X} {M : ℚ}
    (sparse : Sparse P blank U 36 M) (on : ∀ a ∈ U, (P a).site 36=w.site 36) :
    Input P w U .centered (fun _ => M) := by
  have total := sparseCount sparse
  refine ⟨Or.inr rfl,fun _ => (Nat.cast_nonneg _).trans total,fun a ha => iff_of_true (on a ha) rfl,
    ?_,?_,?_⟩
  · intro r hr c
    have ne : r.toll ≠ 1 := by
      intro z
      rw [farStart z] at c
      contradiction
    cases r with
    | initial m =>
      have q := longPrice (r:=.initial m) hr (by simp) sparse
        (filter_subset (fun a => Models8 (P a) w (.initial m)) U) (w:=w)
        (fun a ha => (mem_filter.mp ha).2)
      rw [bits8,mul_comm,←mul_div_assoc,mul_one]
      exact q
    | dark => contradiction
    | _ => exact (ne rfl).elim
  · intro y _
    exact (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans total
  intro e _
  rw [Reentry.Partial.bandBox]
  apply le_trans (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
  rw [card_product,card_univ,PhysicalRanks.cardColumn,Nat.cast_mul,Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_right total (by norm_num)

def carry (k : Fin 3) (x : Ticket) (p : Fin 44) (g : ℕ) (y : Ticket) :=
  walk k x p.val g false (!((firstFrame k x p.val).turnBit (Event.turn y (p.val+1+g)))) (Event.path k y)

variable {p : Fin 44} {g t : ℕ} {H : Ticket → Prop}

theorem carryDir (x y : Ticket) (k : Fin 3) (p : Fin 44) (g : ℕ)
    (h : p.val+1+g ≤ t) :
    (carry k x p g y).dir t =
      if t=p.val+1+g then !(Event.turn y t) else Event.turn y t := by
  unfold carry walk travel
  simp only [show ¬t < p.val by omega,if_false,show t≠p.val by omega,show ¬t<p.val+1+g by omega]
  split
  next q =>
    subst t
    cases z : (firstFrame k x p.val).reverse <;> simp [FrameOf.turnBit,z]
  rfl

theorem carryInput (late : 36 ≤ p.val+1+g) (early : p.val+1+g ≤ 44)
    (free : Exposed k (p.val+1+g) H)
    (on : ∀ a ∈ batchOf H, (carry k x p g a).site 36=(Event.path k x).site 36) :
    Input (carry k x p g) (Event.path k x) (batchOf H) .centered
      (fun _ => ((batchOf H).card:ℚ) * 2^(p.val+1+g-36)) := by
  refine centerInput ?_ on
  intro V sub e
  have sp := sparsity free V sub (by
    intro a ha b hb
    refine ⟨rfl,fun i l h => ?_⟩
    have eq := (e a ha b hb).2 i (by omega) h
    rw [carryDir _ _ _ _ _ l,carryDir _ _ _ _ _ l] at eq
    change Event.turn a i=Event.turn b i
    split at eq
    · simpa using eq
    exact eq)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right sp (show (0:ℚ) ≤ 2^(p.val+1+g-36) by positivity))
  rw [mul_assoc,←pow_add,show 44-(p.val+1+g)+(p.val+1+g-36)=44-36 by omega]
#print axioms carryInput
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
