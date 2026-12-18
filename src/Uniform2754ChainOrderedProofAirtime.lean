import Uniform2754ChainOrderedProofMeter
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 650000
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

namespace Fourth
open Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins Coins.Forty PhysicalRanks Paired

variable {X : Type}

namespace Batch40
variable (D : Batch40 n X) (w : Path)


theorem ageOuter {r : ℕ} (a : Fin n) (X : Bucket n) (bound : r ≤ 44)
    (start : ∃ d : ℤ, -4 ≤ d ∧ d ≤ 4 ∧ Geometry.same d
      (((Event.path k (X a)).site r).val-((Event.path k x).site r).val : ℤ))
    (hit : ((Event.path k (X a)).site 44) ∈ PhysicalRanks.regions ((Event.path k x).site 44))
    (ne : (Event.path k (X a)).site 44 ≠ (Event.path k x).site 44) : 7 ≤ 44-r := by
  by_contra! u
  obtain ⟨d,g,l,m⟩ := start
  have v := physicalGap (Event.tapes k X) (Event.path k x) r (44-r) a m
  rw [Nat.add_sub_of_le bound] at v
  obtain ⟨z,f,s,t,_⟩ := gapBound v g l
  have w := size_mono (show 44-r ≤ 6 by omega)
  change _ ≤ 64 at w
  have e := supportSeparated (Reentry.nearby hit) f (by omega) (by omega)
  rw [e] at f
  apply ne
  apply Fin.ext
  change Geometry.same 0 (((Event.path k (X a)).site 44).val-((Event.path k x).site 44).val : ℤ) at f
  unfold Geometry.same at f
  omega

theorem outerAge (a : Fin n) (X : Bucket n) (hx : v.H a (X a)) (hi : j ≤ 43)
    (hit : ((Event.path k (X a)).site 44) ∈ PhysicalRanks.regions ((Event.path k x).site 44))
    (ne : (Event.path k (X a)).site 44 ≠ (Event.path k x).site 44) : 7 ≤ 44-begins v a := by
  have t := beginsUpper v a
  rcases mem_union.mp (v.all a) with m|c
  · rcases mem_union.mp m with m|u
    · rw [begins,if_pos m]
      have b := v.valid a m
      apply ageOuter a X (by omega) _ hit ne
      have f := v.site a m _ hx
      simp only [releaseFrame,FrameOf.atSite,Geometry.same,Geometry.orient,Geometry.size,pow_zero,one_mul] at f
      split at f
      · exact ⟨-v.d a,by omega,by omega,by unfold Geometry.same;omega⟩
      · exact ⟨v.d a,b.2.2.1,b.2.2.2,f.symm⟩
    have e := disjoint_left.mp v.disjoint u
    rw [begins,if_neg e,if_pos u]
    decide
  have e := disjoint_left.mp v.separate c
  rw [mem_union,not_or] at e
  rw [begins,if_neg e.1,if_neg e.2]
  apply ageOuter a X (by omega) _ hit ne
  exact ⟨0,by decide,by decide,by rw [v.center a c _ hx,sub_self];rfl⟩
theorem closeOuter {a w : Path} {t : ℕ} (e : a.site t = w.site t)
    (lo : 36≤t) (hi : t≤44) (hit : a.site 44 ∈ PhysicalRanks.regions (w.site 44)) : a.site 44=w.site 44 := by
  have init : Geometry.same 0 (((a.site t).val:ℤ)-(w.site t).val) := by rw [e,sub_self];rfl
  have u := physicalGap (unitTape a) w t (44-t) () init
  rw [Nat.add_sub_of_le hi] at u
  obtain ⟨v,z,l,h,ll,hh,q⟩ := u
  have sz := size_mono (show 44-t≤8 by omega)
  change size (44-t) ≤ 256 at sz
  rw [mul_zero,zero_add] at q
  have t0 := supportSeparated (Reentry.nearby hit) q (by omega) (by omega)
  rw [t0] at q
  apply Fin.ext
  change Geometry.same 0 (((a.site 44).val:ℤ)-(w.site 44).val) at q
  unfold Geometry.same at q
  omega


def canJoin (a : Fin n) :=
  a ∈ v.R → v.d a = 0 ∨ 2049 < (1+(v.d a).natAbs)*2^(40-v.r a)

theorem mayJoin {y : Ticket} (past : SamePast k j x y) (h : j ≤ 39)
    (a : Fin n) (real : v.H a (b a))
    (center : (Event.path k (b a)).site 40=(Event.path k y).site 40) :
    canJoin v a := by
  intro m
  obtain ⟨pos,top,lo,hi⟩ := v.valid a m
  have f := v.site a m _ real
  simp only [releaseFrame,FrameOf.atSite,Geometry.same,Geometry.orient,Geometry.size,pow_zero,one_mul] at f
  have su {d : ℤ} (init : Geometry.same d
        (((Event.path k (b a)).site (v.r a)).val-((Event.path k x).site (v.r a)).val : ℤ))
        (mot : d≠0) : 2049 < (1+d.natAbs)*2^(40-v.r a) := by
    rw [←past.sites (v.r a) top] at init
    have g := physicalGap (Event.tapes k b) (Event.path k y) (v.r a) (40-v.r a) a init
    rw [Nat.add_sub_of_le (show v.r a≤40 by omega)] at g
    change Geometry.gap d _ (((Event.path k (b a)).site 40).val-((Event.path k y).site 40).val : ℤ) at g
    rw [center,sub_self] at g
    exact gapZero g mot
  by_cases u : v.d a=0
  · exact Or.inl u
  right
  split at f
  · simpa using su (d:= -v.d a) (by unfold Geometry.same;omega) (by omega)
  exact su f.symm u
#print axioms mayJoin



variable {y : Ticket}
def awaySet (y : Ticket) (a : Fin n) :=
  (batchOf (v.H a)).filter (fun z => (Event.path k z).site 40≠(Event.path k y).site 40)
theorem currentAway (q : SamePast k j x y) (lo : 32 ≤ j) (hi : j ≤ 39)
    (a : Fin n) (m : a ∈ v.C) :
    ((awaySet v y a).card:ℚ) ≤
      ((batchOf (v.H a)).card:ℚ) * (1-1/2^(40-(j+1))) := by
  let d := 40-(j+1)
  let t := j+1
  let B := batchOf (v.H a)
  let w := Event.path k y
  let S := B.filter (fun z => (Event.path k z).site 40=w.site 40)
  let c := read w t d
  have ht : t+d=40 := by unfold t d;omega
  have inj := (involBits (show t+d ≤ 46 by omega)).injective
  have sub : B.card ≤ (S ×ˢ (univ : Finset (Bits d))).card := by
    apply card_le_card_of_injOn (fun z => spliceBits t (z,c))
    · intro z hz
      have h : v.H a z := (takeTicket _ _).mp hz
      have e : (Event.path k z).site t=w.site t := (v.center a m z h).trans (q.sites t le_rfl).symm
      refine mem_product.mpr ⟨mem_filter.mpr ⟨(takeTicket _ _).mpr
        (v.stay a m t le_rfl d z c h),?_⟩,mem_univ _⟩
      change (Event.path k (Wide.replace z t c)).site 40 = w.site 40
      rw [←ht,Fin.ext_iff,position _ t d,position w t d,Wide.start k z t c le_rfl (by omega),
        Wide.extract k z t c (by omega),e]
    exact fun _ _ _ _ eq => congrArg Prod.fst (inj eq)
  rw [card_product,card_univ,bitCount] at sub
  have sc : (B.card:ℚ)*(1/2^d) ≤ S.card := by
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    exact_mod_cast sub
  have card : (awaySet v y a).card + S.card = B.card := by
    have e : awaySet v y a =
        B.filter (fun z => (Event.path k z).site 40 ≠ w.site 40) := by
      ext z
      simp [awaySet,B,w]
    rw [e,add_comm]
    exact card_filter_add_card_filter_not _
  have card' : ((awaySet v y a).card:ℚ) + S.card = B.card := by exact_mod_cast card
  change _ ≤ (B.card:ℚ)*(1-1/2^d)
  rw [mul_sub,mul_one];linarith


variable {r : Run} {w : Path} {P : X → Path} {U : Finset X} {M : ℚ}
theorem fly (m : ∀ x∈U,Models (P x) w 40 r) (h : r≠.dark) (v : r.valid)
    (u : Sparse P blank U (40+r.first) M) :
    (U.card:ℚ) ≤ M*directMass r 1 := by
  obtain ⟨a,b,c⟩ := Run.span v h
  have y := Paired.sparseStep P (r:=Choice.plain r) (s:=40) (w:=w) (n:=0)
    (fun _ => ()) {()} u (Subset.refl _) (fun x j => ⟨m x j,trivial⟩)
    (show r.first ≤ r.finalBit from by omega) (Nat.add_zero _) (show 40+r.finalBit≤44 from by omega)
    (fun _ _ => mem_singleton_self _) (fun _ _ _ _ _ => ⟨rfl,funext fun i => Fin.elim0 i⟩)
  simpa only [directMass,Choice.shape,card_singleton,Nat.cast_one,one_mul,Nat.add_sub_add_left,
    mul_one_div] using sparseCount y

def premium (i : Fin n) (live : Bool) :=
  if live then
    if canJoin v i then 1/(2:ℚ)^min 11 (40-begins v i) else 0
  else if i ∈ v.C then 0 else ratePer v i

theorem premiumNN (i : Fin n) (live : Bool) : 0≤premium v i live := by
  unfold premium
  split_ifs <;> first | positivity | exact rateNN v i

theorem arrival {a : Path} (m : Models a w 40 r) (fee : r.toll=1) :
    ∃ b, a.site (40+r.first) = Reentry.source (w.site (40+r.first)) b := by
  rw [(Reentry.contact m fee).2]
  have h := Run.arriving m.1 fee
  unfold Reentry.destination
  cases q : r.atSlot r.first <;> rw [q] at h <;> first | contradiction | exact ⟨_,rfl⟩


open Reentry.Uniform2754.HighSource.LateCount.Full
local notation "Pop" => Reentry.Uniform2754.HighSource.LateCount.Full.Population

theorem plainRun (v : Pop k n p.val x) (i : Fin n) (lo : 36≤p.val) (hi : p.val<40)
    (r : Run) (h : r.valid) (ne : r≠.dark) :
    (((batchOf (v.H i)).filter fun y => Models (Event.path k y) (Event.path k x) 40 r).card:ℚ) ≤
      ((batchOf (v.H i)).card:ℚ)*premium v i (r.atSlot 0).central * directMass r 1 := by
  let T := (batchOf (v.H i)).filter fun y => Models (Event.path k y) (Event.path k x) 40 r
  have nn := premiumNN v i (r.atSlot 0).central
  rcases T.eq_empty_or_nonempty with empty|⟨a,ha⟩
  · change (T.card:ℚ) ≤ _
    rw [empty,card_empty,Nat.cast_zero]
    unfold directMass
    positivity
  have mod (y : Ticket) (hy : y∈T) := (mem_filter.mp hy).2
  have real : v.H i a := (takeTicket _ _).mp (mem_filter.mp ha).1
  have u := beginsUpper v i
  obtain ⟨_,f,g⟩ := Run.span h ne
  refine fly mod ne h ?_
  by_cases fee : r.toll=1
  · have demand := arrival (mod a ha) fee
    have old : i∉v.C := by
      intro c
      have st := v.center i c _ real
      have at0 : (firstFrame k x p.val).atSite 0 ((Event.path k a).site (p.val+1)) 1 := by
        rw [st];exact anchor k x p.val
      exact noLater (t:=40+r.first) lo hi at0 (.inl ⟨by omega,by omega,demand⟩)
    rw [premium,farStart fee,if_neg (by decide : ¬false=true),if_neg old]
    obtain ⟨b,hb⟩ := demand
    obtain ⟨age,cost⟩ := billed v i (fun _ => a) real (by omega) (by omega)
      (40+r.first) (.inr (.inl ⟨by omega,b,hb⟩))
    refine sparseMono (Event.path k)
      (sparsePoint (freeFresh v i) age (by omega)
        (Reentry.destination (Event.path k x) 40 r).1 T (filter_subset _ _)
        (fun _ hy => (Reentry.contact (mod _ hy) fee).2))
      (Subset.refl _) ?_
    rw [billEq]
    exact mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _)
  have off : r.first=0 ∧ (r.atSlot 0).central=true := by
    cases r <;> simp [Run.toll,Run.first,Run.atSlot,Reentry.Event.central] at ne fee ⊢
    split_ifs <;> first | rfl | omega
  have same (y : Ticket) (hy : y∈T) : (Event.path k y).site 40=(Event.path k x).site 40 :=
    (Reentry.sameCenter _ _ 40 0).mp (by rw [(mod y hy).2 0 (by decide)]; exact off.2)
  have ok := mayJoin v (b:=fun _ => a) (y:=x) ⟨rfl,rfl,fun _ _ => rfl⟩ (by omega) i real (same a ha)
  rw [premium,off.1,Nat.add_zero,if_pos off.2,if_pos ok]
  exact sparsePoint (freeFresh v i) (by omega) (by decide) _ T (filter_subset _ _) same
#print axioms plainRun


theorem plainPin (v : Pop k n p.val x) (i : Fin n) (lo : 36≤p.val) (hi : p.val<40)
    (e : Pin) (hs : stampLate (Event.path k x) e) :
    (((awaySet v x i).filter fun y => extendedSite (Event.path k y) (columnAt k y) e.1=e.2).card:ℚ) ≤
      ((batchOf (v.H i)).card:ℚ)*premium v i false := by
  let T := (awaySet v x i).filter fun y => extendedSite (Event.path k y) (columnAt k y) e.1=e.2
  rcases T.eq_empty_or_nonempty with empty|⟨a,ha⟩
  · change (T.card:ℚ) ≤ _
    rw [empty,card_empty,Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (premiumNN v _ _)
  have last : e.1 ≤ 45 := by
    obtain ⟨d,u,j,hj,z,_,_,rfl⟩ := hs
    simp only [Reentry.Partial.letter];omega
  have same (y : Ticket) (hy : y∈T) : (Event.path k y).site e.1=e.2 := by
    have c := (mem_filter.mp hy).2
    rw [←extSite _ _ last] at c
    have z : completePath (Event.path k y) (columnAt k y) = Event.path k y :=
      congrFun (asPath k (n:=1) (fun _ => y)) 0
    rwa [z] at c
  have real : v.H i a := (takeTicket _ _).mp (mem_filter.mp (mem_filter.mp ha).1).1
  have old : i∉v.C := by
    intro c
    have st := v.center i c _ real
    have at0 : (firstFrame k x p.val).atSite 0 ((Event.path k a).site (p.val+1)) 1 := by
      rw [st];exact anchor k x p.val
    exact noLater (t:=e.1) lo hi at0 (.inr (by rw [same a ha];exact hs))
  rw [premium,if_neg (by decide : ¬false=true),if_neg old]
  have use : Appointment (k:=k) (j:=p.val) (x:=x) i (fun _ => a) e.1 := by
    obtain ⟨d,u,j,hj,z,zl,zh,rfl⟩ := hs
    refine .inl ⟨36+d.val,j,z,by omega,rfl,zl,by have := size_pos j;omega,?_⟩
    change (siblingFrame (Event.path k x) (36+d.val)).atSite j
      ((Event.path k a).site (36+d.val+1+j)) (1024+z)
    have zz := same a ha
    simp only [Reentry.Partial.letter] at zz
    rw [zz]
    exact atTarget ..
  obtain ⟨age,cost⟩ := billed v i _ real (by omega) (by omega) _ use
  let P := fun y => v.H i y ∧ (Event.path k y).site e.1=e.2
  have bound : probability P ≤ _ := pointAfter (freeFresh v i) age (by omega) e.2
  have count (Q : Ticket → Prop) :
      probability Q = ((batchOf Q).card:ℚ) / Fintype.card Ticket := by
    unfold probability avg Masks.ind batchOf
    rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [count P,count (v.H i),div_mul_eq_mul_div,billEq] at bound
  have lim := (div_le_div_iff_of_pos_right (by positivity : (0:ℚ) < Fintype.card Ticket)).mp bound
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_))
    (lim.trans (mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg _)))
  intro y hy
  exact (takeTicket _ _).mpr ⟨(takeTicket _ _).mp (mem_filter.mp (mem_filter.mp hy).1).1,same y hy⟩
#print axioms plainPin


theorem plainTail (v : Pop k n p.val x) (i : Fin n) (lo : 36≤p.val) (hi : p.val<40)
    {b : Bucket n} (gen : generated v b)
    (r : Run) (h : r.valid) (ne : r≠.dark) (y : Site × Col) :
    ((((batchOf (v.H i)).filter fun a => Models (Event.path k a) (Event.path k x) 40 r).filter
      (fun a => closeTag k a=y)).card:ℚ) ≤
      ((batchOf (v.H i)).card:ℚ)*premium v i (r.atSlot 0).central * directMass r 1/Fintype.card Col := by
  let T := (batchOf (v.H i)).filter fun a => Models (Event.path k a) (Event.path k x) 40 r
  have closed : closedAt k 44 T := by
    intro a ha c h
    refine mem_filter.mpr ⟨Close.quiet v gen i _ (mem_filter.mp ha).1 c h,?_⟩
    have same : same44 (Event.path k (finishColumn k a c)) (Event.path k a) :=
      ⟨fun _ m => Ordered.paintSite k a (draw k a).2.1 c m,fun _ m => Ordered.paintTurn k a (draw k a).2.1 c m⟩
    exact (same44.models (le_refl 40) same ⟨fun _ _ => rfl,fun _ _ => rfl⟩).mpr (mem_filter.mp ha).2
  have sep : separates k 44 (columnAt k) := by
    intro a b e
    exact ⟨Or.inr (congrArg Prod.fst e),congrArg Prod.snd e⟩
  refine le_trans (inspectColumn (columnAt k) sep closed (filter_subset _ _) ?_) ?_
  · intro a ha z hz
    exact congrArg Prod.snd ((mem_filter.mp ha).2.trans (mem_filter.mp hz).2.symm)
  rw [Nat.sub_self,pow_zero,mul_one]
  exact div_le_div_of_nonneg_right (plainRun v i lo hi r h ne) (Nat.cast_nonneg _)


theorem plainEdge (v : Pop k n p.val x) (i : Fin n) (lo : 36≤p.val) (hi : p.val<40)
    {b : Bucket n} (gen : generated v b)
    (y : Site × Col) (ok : Reentry.Partial.allowed ((Event.path k x).site 44) false y.1) :
    (((awaySet v x i).filter (fun a => closeTag k a=y)).card:ℚ) ≤
      ((batchOf (v.H i)).card:ℚ)*premium v i false/Fintype.card Col := by
  let T := (awaySet v x i).filter (fun a => closeTag k a=y)
  rcases T.eq_empty_or_nonempty with empty|⟨a,ha⟩
  · change (T.card:ℚ) ≤ _
    rw [empty,card_empty,Nat.cast_zero]
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (premiumNN v _ _)) (Nat.cast_nonneg _)
  have live : (Event.path k a).site 44 ∈ PhysicalRanks.regions ((Event.path k x).site 44) := by
    rw [show (Event.path k a).site 44=y.1 from congrArg Prod.fst (mem_filter.mp ha).2]
    change y.1 ∈ PhysicalRanks.regions ((Event.path k x).site 44) at ok
    exact ok
  have ne : (Event.path k a).site 44 ≠ (Event.path k x).site 44 :=
    by intro eq; rw [eq] at live; exact (PhysicalRanks.regionEnd ((Event.path k x).site 44)).1 live
  have real : v.H i a := (takeTicket _ _).mp (mem_filter.mp (mem_filter.mp ha).1).1
  have old : i∉v.C := by
    intro c
    exact ne (closeOuter (v.center i c _ real) (by omega) (by omega) live)
  rw [premium,if_neg (by decide : ¬false=true),if_neg old]
  have age := outerAge v i (fun _ => a) real (by omega) live ne
  have coeff : Close.pointRate (begins v i) ≤ ratePer v i := by
    unfold Close.pointRate ratePer guardUnits
    rw [billEq,max_eq_right age]
    exact div_le_div_of_nonneg_right (le_max_right _ _) (by norm_num)
  have q := Close.plainPrice (freeFresh v i) ((beginsUpper v i).trans (by omega))
      (Close.quiet v gen i) y
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (q.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left coeff (Nat.cast_nonneg _)) (Nat.cast_nonneg _)))
  exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩

def plainRate (i : Fin n) (b : Option Bool) :=
  match b with
  | none => if i∈v.C then 1-1/(2:ℚ)^(40-(j+1)) else 1
  | some z => premium v i z

theorem ratePos (i : Fin n) (b : Option Bool) : 0 ≤ plainRate v i b := by
  cases b
  · simp only [plainRate]
    split
    · exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℚ)<1)
        (one_le_pow₀ (by norm_num : (1:ℚ)≤2)) |>.trans_eq (by norm_num))
    norm_num
  exact premiumNN v _ _

theorem unmarked (v : Pop k n p.val x) (i : Fin n) (lo : 36≤p.val) (hi : p.val<40)
    {b : Bucket n} (gen : generated v b)
    {m : ℕ} (D : Batch40 m Ticket) (q : Fin m)
    (u : D.U q=batchOf (v.H i)) (path : D.path q=Event.path k) (col : D.color q=columnAt k)
    (fee : ∀ z,D.cash q z=((batchOf (v.H i)).card:ℚ)*plainRate v i z) :
    D.Price (Event.path k x) q := by
  constructor
  · intro z;rw [fee];exact mul_nonneg (Nat.cast_nonneg _) (ratePos v _ _)
  · rw [absent,u,path,fee,plainRate]
    split
    next c => exact currentAway v ⟨rfl,rfl,fun _ _ => rfl⟩ (by omega) (by omega) i c
    rw [mul_one];exact Nat.cast_le.mpr (card_filter_le ..)
  · intro r h ne
    rw [flight,u,path,linePrice,fee]
    exact plainRun v i lo hi r h ne
  · intro e hs
    simp only [absent,u,path,col,fee]
    exact plainPin v i lo hi e hs
  · intro r h ne y _
    simp only [flight,tag,u,path,col,linePrice,fee]
    exact plainTail v i lo hi gen r h ne y
  · intro y ok
    simp only [absent,tag,u,path,col,fee]
    exact plainEdge v i lo hi gen y ok
#print axioms unmarked

end Batch40
end Fourth
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
