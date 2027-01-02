import Uniform2754OrdinaryHistoryProbePoolBlock
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

section
section
section
section
section
section
section
section
section
section
section
namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance pricesProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {α : Type} (w : List Bool → Path) (t A : ℕ)
    (Z : List Bool → Rim.Span → Family α) (T : RimArithmetic.Rates)

theorem blockPrices (lo : 36≤t) (hi : t+4≤44)
    (cover : ∀ ys ∈ Seam.Tree.words 4,bits (w ys) t 4=ys)
    (next : ∀ ys, Prices T (Z ys)) :
    Prices (RimArithmetic.rationalBlock (heights t 4) A T)
      (fun U => blockFamily w t U Z A) := by
  intro U c h small
  rw [RimArithmetic.rationalBlock,pooledPhysical t 4 lo hi U w cover,unroll]
  apply sum_congr rfl
  intro ys _
  apply sum_congr rfl
  intro D _
  let s : SlotDraw := ⟨ys,D⟩
  let B := child w t U Z s
  let m := message w t U s
  let p := shape w t U s
  have law (i j : ℕ) (z : i+j≤c+h) :
      T (cut m.last) i j = ∑ a ∈ B.domain,B.weight a*(B.center a^i*B.active a^j) :=
    next ys m.last i j (z.trans small)
  change (-1:ℚ)^D.card * RimArithmetic.rationalRow A T p (cut m.last) m.count c h = _
  rw [rowMixture B.domain B.weight B.center B.active T A p (cut m.last) m.count c h law,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [←uniformLast]
  simp only [sum_div,mul_sum]
  apply sum_congr rfl
  intro i _
  change (-1:ℚ)^D.card * (B.weight a *
    (affine p (digitsLast i.val) (B.center a)^c *
      (((A:ℚ)-m.count)/256+B.active a+primary p (digitsLast i.val) (B.center a)/256)^h / 2025 /16)) =
      (-1:ℚ)^D.card * B.weight a / 32400 *
    (affine p (digitsLast i.val) (B.center a)^c *
      (((A:ℚ)-m.count)/256+B.active a+primary p (digitsLast i.val) (B.center a)/256)^h)
  ring

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance modelProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type}

structure Targets (J : Type) where
  first : List Bool → Path
  second : List Bool → List Bool → Path
  last : List Bool → List Bool → PhysicalRanks.Column → Path
  rank : List Bool → List Bool → PhysicalRanks.Column → Ranks J
  early : ∀ ys ∈ Seam.Tree.words 4,bits (first ys) 36 4=ys
  late : ∀ ys zs,zs ∈ Seam.Tree.words 4 → bits (second ys zs) 40 4=zs
  guard₁ : ∀ ys zs c,(last ys zs c).dir 44=c.1
  guard₂ : ∀ ys zs c,(last ys zs c).dir 45=c.2.1
  goal : ∀ ys zs c,(rank ys zs c).last=PhysicalRanks.word c.2.2.1
  col : ∀ ys zs c d,(rank ys zs c).column d=PhysicalRanks.word d.2.2.1

abbrev FullDraw := BlockDraw (BlockDraw GuardDraw)
def Targets.domainLaw (d : Targets J) (U : Rim.Span) : Family FullDraw :=
  blockFamily d.first 36 U
    (fun ys V => blockFamily (d.second ys) 40 V
      (fun zs => guardFamily (d.last ys zs) (d.rank ys zs)) 56) 179

theorem Targets.exact (d : Targets J) (c h : ℕ) (size : c+h≤78) :
    RimArithmetic.transfer c h =
      (d.domainLaw (fun _ => 0)).power c h := by
  have guard (ys zs : List Bool) :=
    guardPrices (d.last ys zs) (d.rank ys zs) (d.guard₁ ys zs) (d.guard₂ ys zs)
      (d.goal ys zs) (d.col ys zs)
  have later (ys : List Bool) :=
    blockPrices (d.second ys) 40 56 _ _ (by decide) (by decide) (d.late ys) (guard ys)
  have early := blockPrices d.first 36 179 _ _ le_rfl (by decide) d.early later
  rw [RimArithmetic.transfer_normalized c h size]
  exact early (fun _ => 0) c h size

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance repsProbe : DecidableEq Probe := Classical.typeDecidableEq Probe

variable {w a : Path} {t n : ℕ}

theorem bitsCompile (h : bits w t n=bits a t n) (X : ℕ → Leaves) (U : Rim.Span) :
    Rim.compile w X t n U = Rim.compile a X t n U := by
  induction n generalizing t U with
  | zero => rfl
  | succ n ih =>
    rw [bits,bits,List.cons.injEq] at h
    simp only [Rim.compile,h.1,ih h.2]

theorem bitsLabels (L : List Rim.Label) (h : bits w t L.length=bits a t L.length) :
    labeled w t L=labeled a t L := by
  induction L generalizing t with
  | nil => rfl
  | cons p L ih =>
    rw [List.length_cons,bits,bits,List.cons.injEq] at h
    rw [labeled,labeled,h.1,ih h.2]

theorem bitsStack (h : bits w t n=bits a t n) :
    stack w t n=stack a t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [bits,bits,List.cons.injEq] at h
    have f : twoBits w t=twoBits a t := by funext z; simp only [twoBits,h.1]
    rw [stack,stack,ih h.2,tests,tests,twoWords,twoWords,f]

theorem stackNoGuard (w : Path) (t n : ℕ) (i : Fin 4) : Probe.last i ∉ stack w t n := by
  induction n generalizing t with
  | zero => simp [stack]
  | succ n ih => simp [stack,tests,ih]

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance menuProbe : DecidableEq Probe := Classical.typeDecidableEq Probe

theorem laterStack (w : Path) (t n : ℕ) {q : Probe} (h : q ∈ stack w t n) :
    ∃ s ys,q = Probe.later s ys ∧ t ≤ s ∧ s < t+n := by
  induction n generalizing t with
  | zero => simp [stack] at h
  | succ n ih =>
    rw [stack,mem_union] at h
    rcases h with h|h
    · obtain ⟨ys,_,rfl⟩ := mem_image.mp h
      exact ⟨_,_,rfl,le_rfl,by omega⟩
    obtain ⟨s,ys,rfl,l,r⟩ := ih _ h
    exact ⟨_,_,rfl,by omega,by omega⟩

theorem noLater (s : ℕ) (ys : List Bool) : Probe.later s ys ∉ guardSet := by
  simp [guardSet]

theorem menuEq (w : Path) : twoMenu w = stack w 36 4 ∪ (stack w 40 4 ∪ guardSet) := by
  rw [allTests,union_comm guardSet,←union_assoc]
  congr 1
  exact (show stack w 36 (4+4) = _ from by
    have h (t n : ℕ) : stack w t (n+4) = stack w t n ∪ stack w (t+n) 4 := by
      induction n generalizing t with
      | zero => simp [stack]
      | succ n ih =>
        rw [show n+1+4=n+4+1 by omega,stack,ih,←union_assoc,
          show t+1+n=t+(n+1) by omega]
        rfl
    exact h _ _)

theorem stacksAway (w : Path) : Disjoint (stack w 36 4) (stack w 40 4 ∪ guardSet) := by
  rw [disjoint_left]
  intro q y z
  obtain ⟨i,ys,rfl,_,hi⟩ := laterStack _ _ _ y
  have h := (mem_union.mp z).resolve_right (noLater i ys)
  have lo := ((stackIff _ _ _ _ _).mp h).1
  omega

theorem guardAway (w : Path) : Disjoint (stack w 40 4) guardSet := by
  rw [disjoint_left]
  intro q y
  obtain ⟨i,ys,rfl,_⟩ := laterStack _ _ _ y
  exact noLater i ys

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance splitProbe : DecidableEq Probe := Classical.typeDecidableEq Probe

variable (w : Path) {D E B : Finset Probe}
def combined (D E B : Finset Probe) : Rim.Key :=
  let x := Rim.half w 36 (fun _ => 0) D
  (Rim.join x (Rim.half w 40 x.last E),B)

theorem ticketEq (d : D ⊆ stack w 36 4) (e : E ⊆ stack w 40 4) (b : B ⊆ guardSet) :
    Rim.ticket w (D ∪ (E ∪ B))=combined w D E B := by
  have before : D ⊆ Rim.before (twoMenu w) 40 := by
    intro q g
    refine mem_filter.mpr ⟨by rw [menuEq];exact mem_union_left _ (d g),?_⟩
    obtain ⟨i,ys,rfl,_,r⟩ := laterStack _ _ _ (d g)
    simp only [Rim.future]
    omega
  have after : E ∪ B ⊆ Rim.after (twoMenu w) 40 := by
    intro q g
    refine mem_filter.mpr ⟨by rw [menuEq];exact mem_union_right _ (union_subset_union e b g),?_⟩
    rcases mem_union.mp g with a|a
    · obtain ⟨i,ys,rfl,l,_⟩ := laterStack _ _ _ (e a)
      exact l
    obtain ⟨i,_,rfl⟩ := mem_image.mp (b a)
    trivial
  have last : Rim.final (E ∪ B)=B := by
    ext q
    rw [Rim.final,mem_inter,mem_union]
    constructor
    · rintro ⟨h,g⟩
      exact h.resolve_left fun k => disjoint_left.mp (guardAway w) (e k) g
    exact fun h => ⟨Or.inr h,b h⟩
  have same (V : Rim.Span) : Rim.half w 40 V (E ∪ B)=Rim.half w 40 V E := by
    apply Rim.same
    intro i _ _ ys
    rw [mem_union]
    exact ⟨fun h => h.resolve_right fun g => noLater i ys (b g),Or.inl⟩
  rw [Rim.cut w before after,Rim.finish,last,same]
  rfl

theorem joined (g : Rim.Key → ℚ) :
    Rim.paired w (twoMenu w) g =
      ∑ D ∈ (stack w 36 4).powerset,(-1:ℚ)^D.card *
      ∑ E ∈ (stack w 40 4).powerset,(-1:ℚ)^E.card *
      ∑ B ∈ guardSet.powerset,(-1:ℚ)^B.card * g (combined w D E B) := by
  rw [←Rim.pairs,menuEq,parts _ _ (stacksAway w)]
  apply sum_congr rfl
  intro D d
  rw [parts _ _ (guardAway w)]
  apply congrArg ((-1:ℚ)^D.card * ·)
  apply sum_congr rfl
  intro E e
  apply congrArg ((-1:ℚ)^E.card * ·)
  apply sum_congr rfl
  intro B b
  rw [ticketEq w (mem_powerset.mp d) (mem_powerset.mp e) (mem_powerset.mp b)]

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


def extendBits (w : Path) (t : ℕ) (f : ℕ → Bool) : Center.Word :=
  fun i => if 36+i.val ≤ t then w.dir (36+i.val) else f (36+i.val)

variable {w : Path} {t i s : ℕ} (f : ℕ → Bool)
theorem extended (lo : 36 ≤ i) (hi : i < 44) :
    Rim.turn (extendBits w t f) i = if i ≤ t then w.dir i else f i := by
  simp only [Rim.turn,dif_pos (show i-36 < 8 by omega),extendBits,Nat.add_sub_of_le lo]

theorem extendsThrough (w : Path) (t : ℕ) (hi : t < 44) :
    Rim.along (extendBits w t f) w (t+1) := by
  intro i lo stop
  rw [extended f lo (by omega),if_pos (by omega)]

theorem extendsIff (w : Path) (t : ℕ) (lo : 36 ≤ t) (hi : s ≤ 44) :
    s ≤ Rim.firstOff (extendBits w t f) w ↔
      ∀ i,t < i → i < s → f i=w.dir i := by
  rw [←Rim.alongIff hi]
  constructor
  · intro h i l r
    have e := h i (by omega) r
    rwa [extended f (by omega) (by omega),if_neg (by omega)] at e
  intro h i l r
  rw [extended f l (by omega)]
  split
  · rfl
  exact h i (by omega) r

theorem extendsOff (w : Path) (t : ℕ) (lo : 36 ≤ t) (l : t < s) (hi : s < 44)
    (g : s ≤ Rim.firstOff (extendBits w t f) w) :
    f s≠w.dir s ↔ Rim.firstOff (extendBits w t f) w=s := by
  rw [Rim.firstIff (by omega) hi.le,Rim.alongIff hi.le,extended f (by omega) hi,
    if_neg (by omega)]
  simp only [g,true_and,ne_of_lt hi,false_or]

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance idleProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} (rho : Ranks J) (w : Path) (d : Rim.Draw J)
variable {B : Finset Probe} {t : ℕ} {L : List Rim.Label}

theorem pointIff (lo : 36 ≤ t) (f : ℕ → Bool) (b : Bool)
    {q : Probe} (future : Rim.future (t+1) q) (need : required q) :
    Rim.atPoint rho w t b f d q ↔
      ((b=w.dir t ∧ f t= !b) ∧ Rim.respondAt rho w d (Rim.firstOff (extendBits w t f) w) q) := by
  cases q with
  | early | cover => exact False.elim need
  | last i =>
    rw [Rim.atPoint,Rim.moving,Rim.respondAt,extendsIff f w t lo le_rfl,and_assoc]
  | later s ys =>
    have l : t < s := future
    have h : s < 44 := need.2.1
    rw [Rim.atPoint,if_neg l.ne,Rim.moving,←extendsIff f w t lo h.le,Rim.respondAt,and_assoc]
    exact and_congr_right fun _ => and_congr_right fun g =>
      or_congr (extendsOff f w t lo l h g) Iff.rfl

def still (t : ℕ) (b : Bool) (f : ℕ → Bool) (Q : Finset Probe) :=
  ∀ q ∈ Q,¬(required q ∧ Rim.atPoint rho w t b f d q)

theorem stillIff (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (lo : 36 ≤ t) (hi : t < 44) (p : Rim.Label) (f : ℕ → Bool) (b : Bool) :
    still rho w d t b f (Rim.tags B t (p::L)) ↔
      (p.1=false ∨ ¬(b= !(w.dir t) ∧ (f t= !b ∨ rho.goal t ≤ rho.helper d.2 t))) ∧
      ((b=w.dir t ∧ f t= !b) → safe rho w d B (t+1) L (Rim.firstOff (extendBits w t f) w)) := by
  rw [still,Rim.tags,forall_mem_union]
  apply and_congr
  · cases k : p.1 <;> simp [Rim.badge,required,Rim.atPoint,lo,hi]
  constructor
  · intro h g q m z
    exact h q m ⟨z.1,(pointIff rho w d lo f b (Rim.tagDate guard L (t+1) q m) z.1).mpr ⟨g,z.2⟩⟩
  intro h q m z
  have y := (pointIff rho w d lo f b (Rim.tagDate guard L (t+1) q m) z.1).mp z.2
  exact h y.1 q m ⟨z.1,y.2⟩

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


def suffixBit {n : ℕ} (t : ℕ) (z : Fin n → Bool) (i : ℕ) :=
  if h : i-t < n then z ⟨i-t,h⟩ else false

variable {n t : ℕ} (w : Path)

def follows (t : ℕ) : Finset Center.Word := univ.filter fun x => Rim.along x w (t+1)

def project (t : ℕ) (z : Fin n → Bool) :=
  (suffixBit t z t,extendBits w t (suffixBit t z))

theorem bitProject (lo : 36 ≤ t) (size : t+n=44)
    (z : Fin n → Bool) (i : Fin n) :
    (if i.val=0 then (project w t z).1 else Rim.turn (project w t z).2 (t+i.val)) = z i := by
  unfold project
  simp only
  by_cases g : i.val=0
  · rw [if_pos g,suffixBit,dif_pos (by omega)]
    exact congrArg z (Fin.ext (by simp [g]))
  rw [if_neg g,extended _ (by omega) (by omega),if_neg (by omega),
    suffixBit,dif_pos (by omega)]
  exact congrArg z (Fin.ext (by simp))

theorem projectSum (lo : 36 ≤ t) (hi : t < 44) (size : t+n=44)
    (g : Bool × Center.Word → ℚ) :
    (∑ z : Fin n → Bool,g (project w t z)) =
      ∑ r ∈ univ ×ˢ follows w t,g r := by
  apply sum_bij (fun z _ => project w t z)
  · intro z _
    exact mem_product.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,extendsThrough _ w t hi⟩⟩
  · intro x _ y _ e
    funext i
    exact (bitProject w lo size x i).symm.trans (by rw [e,bitProject w lo size y i])
  · rintro ⟨b,v⟩ h
    have pass : Rim.along v w (t+1) := (mem_filter.mp (mem_product.mp h).2).2
    let z : Fin n → Bool := fun i => if i.val=0 then b else Rim.turn v (t+i.val)
    refine ⟨z,mem_univ _,Prod.ext ?_ ?_⟩
    · simp [project,suffixBit,z,show 0<n by omega]
    funext i
    change (if 36+i.val ≤ t then w.dir (36+i.val) else suffixBit t z (36+i.val)) = v i
    have e : Rim.turn v (36+i.val)=v i := by simp [Rim.turn,i.isLt]
    split
    · exact (pass _ (by omega) (by omega)).symm.trans e
    rw [suffixBit,dif_pos (by omega)]
    change (if 36+i.val-t=0 then b else Rim.turn v (t+(36+i.val-t)))=v i
    rw [if_neg (by omega),Nat.add_sub_of_le (by omega),e]
  · exact fun _ _ => rfl

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance followProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} (rho : Ranks J) (w : Path) (d : Rim.Draw J)
variable {t : ℕ}

theorem followsMass (lo : 36 ≤ t) (hi : t < 44) :
    ((follows w t).card:ℚ) = 2^(43-t) := by
  have e := projectSum w lo hi (n:=44-t) (by omega) (fun _ => (1:ℚ))
  simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,mul_one,card_product,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at e
  rw [show 44-t=43-t+1 by omega,pow_succ] at e
  linarith

theorem followsCount (lo : 36 ≤ t) (hi : t < 44)
    (B : Finset Probe) (L : List Rim.Label) :
    (∑ x ∈ follows w t,if safe rho w d B (t+1) L (Rim.firstOff x w) then (1:ℚ) else 0) =
      quietTotal rho w d B (t+1) L := by
  let f := fun x => Rim.firstOff x w
  have pass (x : Center.Word) : x∈follows w t ↔ t+1 ≤ f x := by
    simp only [follows,mem_filter,mem_univ,true_and,Rim.alongIff (show t+1≤44 by omega),f]
  have h : ∀ x ∈ follows w t,f x ∈ Icc (t+1) 44 :=
    fun x hx => mem_Icc.mpr ⟨(pass x).mp hx,(Rim.firstSpec x w).2.1⟩
  rw [←sum_fiberwise_of_maps_to h,quietTotal,Nat.cast_sum]
  apply sum_congr rfl
  intro u hu
  have b := mem_Icc.mp hu
  have e : ((follows w t).filter (fun x => f x=u)).card=2^(43-u) := by
    rw [←Rim.firstCount w (show 36 ≤ u by omega) b.2]
    congr 1
    ext x
    simp only [mem_filter,mem_univ,true_and,pass,f]
    exact and_iff_right_of_imp (by intro z;rw [z];exact b.1)
  have j : (∑ x ∈ (follows w t).filter (fun x => f x=u),
      if safe rho w d B (t+1) L (Rim.firstOff x w) then (1:ℚ) else 0) =
      ∑ _x ∈ (follows w t).filter (fun x => f x=u),
      if safe rho w d B (t+1) L u then (1:ℚ) else 0 := by
    apply sum_congr rfl
    intro x hx
    rw [show Rim.firstOff x w=u from (mem_filter.mp hx).2]
  rw [j,sum_const,nsmul_eq_mul,e]
  split <;> simp

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance stillProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} (rho : Ranks J) (w : Path) (d : Rim.Draw J)
variable {B : Finset Probe} {t n : ℕ} {L : List Rim.Label}

def escapes (t : ℕ) (p : Rim.Label) : ℚ :=
  if p.1 then if rho.helper d.2 t < rho.goal t then 1 else 0 else 2

theorem idleCount (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (lo : 36 ≤ t) (hi : t < 44) (p : Rim.Label) (b : Bool) (size : t+n=44) :
    (∑ z : Fin n → Bool,if still rho w d t b (suffixBit t z) (Rim.tags B t (p::L))
      then (1:ℚ) else 0) =
      if b=w.dir t then 2^(43-t)+(quietTotal rho w d B (t+1) L:ℚ)
      else 2^(43-t)*escapes rho d t p := by
  let g : Bool × Center.Word → ℚ := fun r =>
    if (p.1=false ∨ ¬(b= !(w.dir t) ∧ (r.1= !b ∨ rho.goal t ≤ rho.helper d.2 t))) ∧
        ((b=w.dir t ∧ r.1= !b) → safe rho w d B (t+1) L (Rim.firstOff r.2 w))
    then 1 else 0
  have e := projectSum w lo hi size g
  refine Eq.trans ?_ (e.trans ?_)
  · apply sum_congr rfl
    intro z _
    exact if_congr (stillIff rho w d guard lo hi p _ b) rfl rfl
  rw [sum_product,Fintype.sum_bool,←followsCount rho w d lo hi B L]
  have mass := followsMass w lo hi
  cases b <;> cases h : w.dir t <;> cases k : p.1 <;>
    by_cases m : rho.helper d.2 t < rho.goal t <;>
    simp [g,h,k,m,escapes,not_le,mass,add_comm] <;> ring

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


local instance feeProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J : Type} [Fintype J] (v : J → ℚ) (rho : Ranks J) (w : Path)
variable {B : Finset Probe} {t : ℕ} {L : List Rim.Label}

def sideValue (d : Rim.Draw J) (B : Finset Probe) (t : ℕ) (p : Rim.Label)
    (L : List Rim.Label) (b : Bool) : ℚ :=
  if b=w.dir t then 1/2 + (quietTotal rho w d B (t+1) L:ℚ)/2^(44-t)
    else escapes rho d t p / 2

theorem sideAverage (guard : ∀ q ∈ B,∀ i,Rim.future i q)
    (lo : 36 ≤ t) (hi : t < 44) (p : Rim.Label) (b : Bool) :
    Rim.quietFee v rho (Rim.side w lo hi.le b) (Rim.tags B t (p::L)) =
      ∑ d : Rim.Draw J,v d.2 / 1020 * sideValue rho w d B t p L b := by
  let u := Rim.side w lo hi.le b
  have stamp : Rim.stamp u=t := Rim.sideStamp w lo hi.le b
  have which : Rim.which u=b := Rim.sideWhich w lo hi.le b
  let n := 8-u.val.1.val
  have size : t+n=44 := by unfold n; unfold Rim.stamp at stamp; omega
  unfold Rim.quietFee
  rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  have a (z : Fin n → Bool) :
      (∀ q ∈ Rim.tags B t (p::L),¬ Rim.localTest rho u (c,z) j q) ↔
      still rho w (c,j) t b (suffixBit t z) (Rim.tags B t (p::L)) := by
    have h : Rim.readDir u (c,z)=suffixBit t z := by
      funext i
      simp only [Rim.readDir,stamp,suffixBit,n]
    simp only [Rim.localTest,stamp,if_pos hi,which,still,h]
  have e := idleCount rho w (c,j) (L:=L) guard lo hi p b size
  refine Eq.trans (b := (∑ z : Fin n → Bool,if still rho w (c,j) t b (suffixBit t z)
    (Rim.tags B t (p::L)) then (1:ℚ) else 0) * (v j / (2^n * 1020))) ?_ ?_
  · rw [sum_mul]
    apply sum_congr rfl
    intro z _
    rw [ite_mul,one_mul,zero_mul]
    exact if_congr (a z) rfl rfl
  rw [e,sideValue,show n=44-t by omega,show 44-t=43-t+1 by omega,pow_succ]
  split <;> field_simp <;> ring

end Seam.Pool
end

namespace Seam.Pool
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open RimArithmetic (Word)
variable {J : Type} [Fintype J] {v : J → ℚ} {rho : Ranks J}

theorem distribution (law : helperLaw v rho)
    (f : Word → Word → PhysicalRanks.Column → ℚ) :
    (∑ d : Rim.Draw J,v d.2 / 1020 * f (four (rho.helper d.2) 36) (four (rho.helper d.2) 40) d.1) =
    avg (fun x => avg (fun y => (∑ c,f x y c)/1020)) := by
  rw [←law (fun x y => (∑ c,f x y c)/1020),Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro j _
  simp only
  rw [←mul_sum]
  ring

theorem avgFixed (a : ℚ) : avg (fun _ => a)=a := by
  rw [←uniformLast]
  simp [sum_const,nsmul_eq_mul]

theorem avgLinear (a b : ℚ) (f : Word → ℚ) :
    avg (fun x => a+b*f x) = a+b*avg f := by
  rw [←uniformLast,←uniformLast f,sum_add_distrib,←mul_sum]
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat]
  ring

def decoupled (v : J → ℚ) (rho : Ranks J) (t : ℕ) (z : Rim.Draw J → ℚ) (u : ℚ) :=
  ∀ f g : Word → ℚ,
    (∑ d : Rim.Draw J,v d.2 / 1020 *
      (f (four (rho.helper d.2) t) + g (four (rho.helper d.2) t)*z d)) =
    avg (fun x => f x+g x*u)

theorem columnLin (f : PhysicalRanks.Column → ℚ) (a b : ℚ) :
    (∑ c : PhysicalRanks.Column,(a+b*f c))/1020 = a+b*((∑ c,f c)/1020) := by
  rw [sum_add_distrib,←mul_sum]
  simp only [sum_const,nsmul_eq_mul,card_univ,PhysicalRanks.cardColumn,Nat.cast_ofNat]
  ring

theorem guardIndependent (law : helperLaw v rho) (z : PhysicalRanks.Column → ℚ) :
    decoupled v rho 40 (fun d => z d.1) ((∑ c,z c)/1020) := by
  intro f g
  rw [distribution law (fun _ y c => f y+g y*z c)]
  simp only [columnLin,avgFixed]

theorem lateIndependent (law : helperLaw v rho) (z : Word → PhysicalRanks.Column → ℚ) :
    decoupled v rho 36 (fun d => z (four (rho.helper d.2) 40) d.1)
      (avg (fun y => (∑ c,z y c)/1020)) := by
  intro f g
  rw [distribution law (fun x y c => f x+g x*z y c)]
  simp only [columnLin,avgLinear]

end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
