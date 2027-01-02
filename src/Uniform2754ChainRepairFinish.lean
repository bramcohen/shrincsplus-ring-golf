import Uniform2754ChainRepairAnchor
import Uniform2754ChainRepairExposure
import Uniform2754ChainRepairSlots
import Uniform2754ChainRepairPulse
import Uniform2754ChainRepairMarks
import Alias29PinEndTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins
variable {u t : ℕ}
theorem shows (m : Reentry.event a w t≠.silent) (l : s≤t) (h : t≤45) :
    ∃ y, y≤t ∧ exposedAt s w a y := by
  induction t,l using Nat.le_induction with
  | base =>
    refine ⟨s,le_rfl,le_rfl,h,?_⟩
    by_cases c : a.site s=w.site s
    · exact Or.inl ⟨rfl,c⟩
    refine Or.inr ⟨w.site s,?_,?_⟩
    · simpa using tapeReach w.site w.dir w.follows s 0
    by_contra miss
    have diff (b d) : step (a.site s) b ≠ step (w.site s) d := fun p => miss (aliasNeeded c p)
    exact m (by simp [Reentry.event,emit,c,diff])
  | succ t lo ih =>
    by_cases c : a.site (t+1)=w.site (t+1)
    · have p : Reentry.event a w t≠.silent := by
        intro e
        have z : (Reentry.event a w (t+1)).central=true := (startEq _ _ _ _).mpr c
        rw [←eventCarry,e] at z
        contradiction
      obtain ⟨y,q,u⟩ := ih p (by omega)
      exact ⟨y,by omega,u⟩
    refine ⟨t+1,le_rfl,by omega,h,Or.inr ⟨w.site (t+1),?_,?_⟩⟩
    · simpa only [Nat.add_sub_of_le (show s≤t+1 by omega)] using
        tapeReach w.site w.dir w.follows s (t+1-s)
    by_contra miss
    have diff (b d) : step (a.site (t+1)) b ≠ step (w.site (t+1)) d := fun p => miss (aliasNeeded c p)
    exact m (by simp [Reentry.event,emit,c,diff])

theorem outerShows {i j : ℕ} {x : ℤ}
    (m : markAt a w i j x) (l : s≤ i) (h : i+1+j≤45) (g : x<size j) :
    exposedAt s w a (i+1+j) := by
  obtain ⟨hx,_,u⟩ := m
  let f := frame w i
  let c := if f.reverse then size j-1-x else x
  let y := size j * (f.site.val : ℤ) + c
  let z : Site := ⟨(y%2049).toNat,by omega⟩
  have e₁ : Geometry.reaches (w.site s).val (i+1-s) f.site.val :=
    next (w:=w) (s:=w.site i) (b:= !(w.dir i)) (by omega)
      (by simpa only [Nat.add_sub_of_le l] using tapeReach w.site w.dir w.follows s (i-s))
  have e₂ : Geometry.reaches f.site.val j z.val := by
    refine ⟨c,?_,?_,?_⟩
    · unfold c;split <;> omega
    · unfold c;split <;> omega
    change Geometry.same y ((y%2049).toNat:ℤ)
    unfold Geometry.same;omega
  have chain {x y z : ℤ} {m n : ℕ} (a : Geometry.reaches x m y)
      (b : Geometry.reaches y n z) : Geometry.reaches x (m+n) z := by
    induction n generalizing z with
    | zero =>
      obtain ⟨v,l,u,e⟩ := a
      exact ⟨v,l,u,Eq.trans e (zeroReach b)⟩
    | succ n ih =>
      obtain ⟨v,d,t,c,e⟩ := oneStep.mp b
      exact oneStep.mpr ⟨v,d,ih t,c,e⟩
  refine ⟨by omega,h,Or.inr ⟨z,?_,?_⟩⟩
  · rw [show i+1+j-s=i+1-s+j by omega];exact chain e₁ e₂
  change f.atSite j (a.site (i+1+j)) (1024+x) at u
  cases r : f.reverse
  · left
    simp only [z,y,c,FrameOf.atSite,Geometry.orient,r,Bool.false_eq_true,if_false,Geometry.same] at u ⊢
    omega
  · right
    simp only [z,y,c,FrameOf.atSite,Geometry.orient,r,if_true,Geometry.same] at u ⊢
    omega
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins
variable {u t : ℕ}
def arrival (a w : Contacts.Path) (u : ℕ) :=
  u≤36 ∨ lit (w.site 36) 36 a u ∨
  ∃ i<36,∃ j≤8,u=i+1+j ∧ ∃ x, x<size j ∧ markAt a w i j x

theorem illuminated (p : exposedAt 36 w a t) : lit (w.site 36) 36 a t := by
  have zero (x : Site) (t : ℕ) : normal 0 36 t x=x := by
    apply Fin.ext
    simp only [normal,siteAt,Fin.val_zero,Nat.cast_zero,mul_zero,sub_zero]
    omega
  have e := normalized (a':=a) p le_rfl p.2.1 (zero _ _).symm
  rw [zero] at e
  exact e

theorem arrival.quiet (h : arrival a w u) (l : 36≤t) (p : t<u) :
    Reentry.event a w t=.silent := by
  rcases h with m|m|⟨i,hi,j,hj,rfl,x,b,g⟩
  · omega
  · by_contra bad
    obtain ⟨q,qt,qe⟩ := shows bad l (by have := m.2.1;omega)
    have := lit.unique m (illuminated qe)
    omega
  exact afterSilent g hj b (by omega) (by omega)

theorem arrival.outer {i j : ℕ} {x : ℤ} (h : arrival a w u) (l : 36≤ i) (p : i+1+j≤45)
    (m : markAt a w i j x) (lt : x<size j) : u≤ i+1+j := by
  rcases h with g|g|⟨a',ha,n,hn,rfl,y,b,e⟩
  · omega
  · exact (lit.unique g (illuminated (outerShows m l p lt))).le
  have z : markAt a w (a'+1+(i-(a'+1))) j x := by
    rwa [Nat.add_sub_of_le (by omega : a'+1≤ i)]
  have d := (laterOuter e hn b z lt).1
  omega

theorem arrival.ofHit {s : ℕ} {t : Wide.Ticket} (hi : s+4≤36)
    (e : t.keeps s a w) : arrival a w (s+t.d.val+1+t.j) := by
  obtain ⟨x,l,g,h⟩ := inGroup.hit e
  have := size_pos t.j
  exact Or.inr (Or.inr ⟨s+t.d.val,by omega,t.j,t.small,rfl,x,by omega,l,by omega,h⟩)
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins
variable {z : Site} {a' w' : Contacts.Path}
open PhysicalRanks

theorem replica (h : Reentry.event a' w' 44=Reentry.event a w 44)
    (x y : GuardWord) : GuardR (endAt a' x) (endAt w' y) ↔ GuardR (endAt a x) (endAt w y) := by
  have z : sends a' w' 44 y.a x.a ↔ sends a w 44 y.a x.a := by rw [sends,h,sends]
  rw [sends_eq,sends_eq,a'.follows,a.follows] at z
  exact z

theorem endMatch (l : B≤44) (p : copies a a' z B 45)
    (h : copies w w' z B 44) (g : copies w w' z B 45)
    (e : Reentry.event a' w' 44=Reentry.event a w 44)
    (x y : GuardWord) (i : Fin 4) :
    Masks.supplies (endAt a' x) (endAt w' y) i ↔ Masks.supplies (endAt a x) (endAt w y) i := by
  have m (a : Contacts.Path) (x : GuardWord) : (endAt a x).mid=a.site 45 := (a.follows 44).symm
  have o (w : Contacts.Path) (y : GuardWord) : (endAt w y).opp=Sibling w 44 := rfl
  have b45 : B≤45 := by omega
  rw [Masks.supplies,Masks.supplies]
  split
  · simp only [GuardS,End.leaf,End.sib,m];simp only [endAt,p.1,p.2,g.1,g.2,←normalStep z b45,normalEq]
  split
  · simp only [GuardT,End.leaf,End.sib,m];simp only [endAt,p.1,p.2,g.1,g.2,←normalStep z b45,normalEq]
  rw [replica e,GuardX,GuardX,m,m,o,o,h.sibling l,p.1,←normalStep z b45,normalPair z b45]
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins
variable {q z : ℕ} {i : Fin n} {b : Bucket n} {t : ℕ} {y : DrawRanks n}
    {r : Draw n} {U : Finset (Fin n)} {e : Plan.Key n} {v : Role} {ys : OrderedOffers n}

structure Pairing (B : ℕ) (z : Site) (a w a' w' : Contacts.Path) (u : ℕ) : Prop where
  top : u≤45
  early : arrival a w u
  mirror : arrival a' w' u
  post : ∀ t,u≤t → t<46 → copies a a' z B t
  base : ∀ t,36≤t → t<46 → copies w w' z B t
  depth : B≤36

theorem pairing (l : B=28 ∨ B=32) (fit : viable q z B k x b ys)
    (pay : Timing.chosen k B x b ys i v)
    (ca : exposes v.bits (r.2 i) ≠ 0) (ta : exposes (readBits x B (46-B)) r.1 ≠ 0) :
    Pairing B ((Event.path k x).site B) (Event.path k (b i)) (Event.path k x)
      (simulated B (r.2 i) v) (target B r) (B+v.lag) := by
  have u := pay.1.2
  have top := u.1.1
  have a : tracks k ((Event.path k x).site B) B v (b i) := ⟨u.1.2.1,u.2⟩
  have c (s) (h : B≤ s) (g : s+4≤36) (Y)
      (e : Wide.Repair.fits q z k b x s Y)
      (p : Timing.onTime k x b s Y i (B+v.lag)) :
      arrival (Event.path k (b i)) (Event.path k x) (B+v.lag) ∧
      arrival (simulated B (r.2 i) v) (target B r) (B+v.lag) := by
    rw [Timing.onTime] at p
    split at p
    · have := p.2.1
      exact ⟨Or.inl (by omega),Or.inl (by omega)⟩
    obtain ⟨t,m,o⟩ := p
    have orig := tagHit e m
    have mapped := tagSimulation (r:=r) h g u orig o.le ca ta
    rw [o]
    exact ⟨arrival.ofHit g orig,arrival.ofHit g mapped⟩
  have h := pay.1.1
  have pair : arrival (Event.path k (b i)) (Event.path k x) (B+v.lag) ∧
      arrival (simulated B (r.2 i) v) (target B r) (B+v.lag) := by
    rw [Timing.whenPaid] at h
    split at h
    · rename_i e
      have t := fit.2
      rw [if_pos e.1] at t
      exact c 28 e.1.le (by decide) ys.1 t h
    split at h
    · exact c 32 (by omega) (by decide) ys.2 fit.1 h
    have g := normalized (a':=simulated B (r.2 i) v) h.2
      (by omega : B≤36) top (siteSame a ca le_rfl (top.trans (by decide)))
    rw [←(followsTarget (r:=r) k ta (by omega : B≤36) (by decide)).1] at g
    exact ⟨Or.inr (Or.inl (illuminated h.2)),Or.inr (Or.inl g)⟩
  exact ⟨top,pair.1,pair.2,fun _ g t => followsRole a ca g t,
    fun _ g p => followsTarget (r:=r) k ta (by omega) p,by omega⟩

namespace Pairing
variable {a' w' : Contacts.Path} {u : ℕ} {z : Site}
theorem eventEq (p : Pairing B z a w a' w' u) (lo : 36≤t) (hi : t<46) :
    Reentry.event a' w' t=Reentry.event a w t := by
  rcases le_or_gt u t with h|h
  · exact copies.event (p.depth.trans lo) (p.post _ h hi) (p.base _ lo hi)
  exact (p.mirror.quiet lo h).trans (p.early.quiet lo h).symm

open PhysicalRanks
theorem guardEq (p : Pairing B z a w a' w' u) (x y : GuardWord) (i : Fin 4) :
    Masks.supplies (endAt a' x) (endAt w' y) i ↔ Masks.supplies (endAt a x) (endAt w y) i :=
  endMatch (p.depth.trans (by decide)) (p.post _ p.top (by decide))
    (p.base _ (by decide) (by decide)) (p.base _ (by decide) (by decide))
    (p.eventEq (by decide) (by decide)) x y i

theorem marker {j : ℕ} {x : ℤ} (p : Pairing B z a w a' w' u) (lo : 36≤t)
    (hi : t+1+j≤45) (m : markAt a w t j x) (g : x<size j) :
    markAt a' w' t j x := by
  have d := p.early.outer lo hi m g
  have e := (p.post _ d (Nat.lt_succ_of_le hi)).1
  exact ⟨m.1,m.2.1,((p.base _ lo (by omega)).siteRelative (p.depth.trans lo) e _).mpr m.2.2⟩
end Pairing
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins
open PhysicalRanks Paired
variable {q z : ℕ} {i : Fin n} {b : Bucket n} {t : ℕ} {v : DrawRanks n}
    {r : Draw n} {T U : Finset (Fin n)} {e : Plan.Key n}

def awake (w : Contacts.Path) (a : Fin n → Contacts.Path) (i : Fin n) :=
  ∃ d : Fin 8, Reentry.event (a i) w (36+d.val) ≠ .silent

structure Finish (w : Contacts.Path) (a : Fin n → Contacts.Path) (v : DrawRanks n)
    (T : Finset (Fin n)) (l : Rows (Fin n)) (f : Fin 4 → Fin n) : Prop where
  layout : pattern l ∈ Reentry.Partial.layouts (Reentry.Partial.counts l)
  keys : Function.Injective (fun x : Slot l => (item l x).key)
  gaps : ∀ d, Reentry.Partial.counts l d=0 ↔ heard a w v T (36+d.val)
  markers : ∀ d,∀ m∈l d,m.i ≤ 8-d.val ∧ m.x≤ size m.i/2 ∧
      markAt (a m.key) w (36+d.val) m.i m.x
  marked : ∀ d,∀ m∈l d,m.key∈T
  active : ∀ i∈T, awake w a i ∨ (∃ d,∃ m∈l d,m.key=i) ∨ ∃ d,f d=i
  team : ∀ d,f d∈T ∧ Masks.supplies (endAt (a (f d)) (column (v.2 (f d)))) (endAt w (column v.1)) d

theorem finishRows {l : Rows (Fin n)} {f : Fin 4 → Fin n}
    (rows : exactRows (Event.path k ∘ b) (Event.path k x) (Wide.Repair.ranks b x) l)
    (m : ∀ d, Masks.supplies (Event.terminal k (b (f d))) (Event.terminal k x) d)
    (pick : T=univ.filter (Plan.selected36 k x b l f))
    {a : Fin n → Contacts.Path} {w : Contacts.Path}
    (lo : B≤36)
    (u : sameLate (B/4) x.2 v.1)
    (data : ∀ j∈T, sameLate (B/4) (b j).2 (v.2 j) ∧
      ∃ s, Pairing B ((Event.path k x).site B) (Event.path k (b j)) (Event.path k x) (a j) w s) :
    Finish w a v T l f := by
  have sub (i) (p : Plan.selected36 k x b l f i) : i∈T :=
    pick.symm ▸ mem_filter.mpr ⟨mem_univ _,p⟩
  have seen (d) (t) (j : t∈l d) : t.key∈T := sub _ (Or.inr (Or.inl ⟨_,_,j,rfl⟩))
  have exactSlot (d : Fin 8) (i) (j : i∈T) :
      sends (a i) w (36+d.val) (digit v.1 (36+d.val)) (digit (v.2 i) (36+d.val)) ↔
      sends (Event.path k (b i)) (Event.path k x) (36+d.val)
        (Event.digits x (36+d.val)) (Event.digits (b i) (36+d.val)) := by
    obtain ⟨z,_,p⟩ := data _ j
    rw [sends,sends,p.eventEq (by omega) (by omega),laterDigit u (by omega),laterDigit z (by omega)]
  refine ⟨rows.layout.1,rows.keys,?_,?_,seen,?_,?_⟩
  · intro d
    rw [rows.layout.2,covered_iff]
    constructor
    · rintro ⟨i,p⟩
      have k : i∈T := sub i (Or.inl ⟨d,by
        intro h
        rw [sends,h] at p
        exact Nat.not_lt_zero _ p⟩)
      exact ⟨i,k,(exactSlot d i k).mpr p⟩
    rintro ⟨i,j,p⟩
    exact ⟨i,(exactSlot d i j).mp p⟩
  · intro d t j
    rcases rows d with h|h
    · rw [h.2] at j;contradiction
    obtain ⟨l,r,g⟩ := halfSmall h.2 j
    obtain ⟨_,_,p⟩ := data _ (seen _ _ j)
    have := size_pos t.i
    exact ⟨l,g,p.marker (by omega) (by omega) r (by omega)⟩
  · intro i p
    obtain ⟨_,_,h⟩ := data _ p
    rcases (mem_filter.mp (show i∈univ.filter (Plan.selected36 k x b l f) by rwa [←pick])).2 with
      ⟨d,g⟩|m
    · exact Or.inl ⟨d,by rwa [h.eventEq (by omega) (by omega)]⟩
    exact Or.inr m
  intro d
  have j : f d ∈ T := sub _ (Or.inr (Or.inr ⟨d,rfl⟩))
  obtain ⟨r,_,p⟩ := data _ j
  exact ⟨j,by rw [columnEq r,columnEq u,p.guardEq];exact m d⟩

theorem terminal (l : B=28 ∨ B=32) (fit : viable q z B k x b e.1)
    (u : U=used B k x b T e.1) (p : Plan.pinned36 k x b T)
    (y : e.2.1.1=readBits x B (46-B))
    (t : sameLate (B/4) x.2 v.1)
    (ch : ∀ i∈U, sameLate (B/4) (b i).2 (v.2 i) ∧ Timing.chosen k B x b e.1 i (e.2.1.2 i))
    (scoreOne : score U e.2.1 r=1) :
    ∃ L f, Finish (target B r) (wire B r e) v T L f := by
  obtain ⟨L,f,h,m,w⟩ := p
  refine ⟨L,f,finishRows h m w (by omega) t ?_⟩
  intro i j
  have hi : i∈U := by rw [u]; exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl j)))
  have d := seen (ne_zero_of_eq_one scoreOne)
  exact ⟨(ch i hi).1,_,pairing (r:=r) l fit (ch i hi).2 (d.2 i hi) (y ▸ d.1)⟩
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
