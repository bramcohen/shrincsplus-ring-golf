import Uniform2754OrderedReleasePrice
import Uniform2754OrderedRecent
import Uniform2754OrderedPrefixTariff
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies}
    {x : Fin n → Seed} {b : Bonus n}

namespace Offers
open Reentry.Partial.Ordered
variable {D E : Finset Seed} {P : ℚ} {start lag date rad time : ℕ}

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Paired.Forest

def shiftGoal (w : Contacts.Path) := goal 0 (tapeOf w)

theorem shiftReleased {a y : Contacts.Path}
    (hi : date ≤ 44) (rel : Released a w date rad)
    (site : y.site date=AnyCut.normal (w.site 0) 0 date (a.site date)) :
    Released y (shiftGoal w) date rad := by
  obtain ⟨d,same,ne,lo,up⟩ := rel
  refine ⟨d,?_,ne,lo,up⟩
  have shifted := (targetOrigin w (B:=0) (Nat.zero_le _) hi).site
  unfold shiftGoal
  rw [site,shifted]
  simp only [AnyCut.normal,siteAt,Geometry.same] at same ⊢
  omega

structure HelperSource (w : Contacts.Path) (s lag date rad : ℕ)
    (k : Fin 3) (A : Finset (Core k)) : Prop where
  before : s ≤ 32
  past : date ≤ s
  small : rad ≤ 4
  closed : Closed (routeOf k) A date
  same : ∀ x∈A,∀ y∈A,(routeOf k x).site date=(routeOf k y).site date
  away : ∀ x∈A,s < date+10 → Released (routeOf k x) w date rad

variable {A : Finset (Core k)} {j a₀ l : ℕ} {paid : Bool}

theorem fixedSupply {X : Type} {p : X → Contacts.Path} {T : Finset X}
    (site : Site) (bits : ℕ → Bool) (past : date ≤ s) (hi : s ≤ 32)
    (endAt : date+j ≤ 44) (sp : Sparse p blank T (date+j) T.card)
    (fixed : ∀ y∈T, AnyCut.normal (w.site 0) 0 date ((p y).site date)=site)
    (known : ∀ y∈T,∀ b<j,(p y).dir (date+b)=bits b) :
    ∃ U : Finset Seed,stable U ∧ Release (w.site 0) 0 s (date+j) p T U ∧
      Sparse play blank U (date+j) U.card ∧ (∀ y∈U,(play y).site date=site) ∧
      U.card=2^(46-j) := by
  exact ⟨frozen site date j bits, frozenStable endAt,
    releaseFrozen (Nat.zero_le _) past (by omega) endAt sp fixed known,
    frozenSparse endAt,fun _ hy => frozenStart hy,frozenCount (by omega)⟩

theorem singleSiteSupply {X : Type} {p : X → Contacts.Path} {T : Finset X}
    (site : Site) (past : date ≤ s) (hi : s ≤ 32)
    (sp : Sparse p blank T date T.card)
    (fixed : ∀ y∈T, AnyCut.normal (w.site 0) 0 date ((p y).site date)=site) :
    ∃ U : Finset Seed,stable U ∧ Release (w.site 0) 0 s date p T U ∧
      Sparse play blank U date U.card ∧ (∀ y∈U,(play y).site date=site) ∧ U.card=2^46 :=
  fixedSupply (j:=0) site (fun _ => false) past hi (by omega) sp fixed
    (fun _ _ _ lt => (Nat.not_lt_zero _ lt).elim)

set_option maxHeartbeats 250000 in
theorem HelperSource.populate (h : HelperSource w s lag date rad k A) (one : A.Nonempty) :
    ∃ U : Finset Seed,stable U ∧ Release (w.site 0) 0 s date (routeOf k) A U ∧
      Recent (shiftGoal w) U s lag date rad U.card ∧ U.Nonempty := by
  obtain ⟨x,hx⟩ := one
  have past := h.past
  have hi := h.before
  let site := AnyCut.normal (w.site 0) 0 date ((routeOf k x).site date)
  have bound : date ≤ 44 := by omega
  obtain ⟨U,st,r,sp,loc,count⟩ := singleSiteSupply (w:=w) site past hi (closedSparse bound h.closed)
    (fun y hy => congrArg (AnyCut.normal (w.site 0) 0 date) (h.same y hy x hx))
  have nonempty : U.Nonempty := card_pos.mp (by rw [count];positivity)
  refine ⟨U,st,r,⟨past,hi,h.small,sp,
    fun y hy z hz => (loc y hy).trans (loc z hz).symm,?_⟩,nonempty⟩
  exact fun y hy young => shiftReleased (date:=date) (y:=play y) bound (h.away x hx young) (loc y hy)

theorem releasedHelper (e : Slice k A w j P (.released a₀ l rad paid))
    (hi : j+1+lag ≤ 32) :
    HelperSource w (j+1+lag) lag (4*a₀+l+1) rad k A := by
  obtain ⟨_,time,av,rel,same⟩ := e.freed a₀ l rad paid rfl
  exact ⟨hi,by omega,by have := av.1;omega,e.closed,same,fun x hx _ => rel x hx⟩

def fromSite (k : Fin 3) (A : Finset (Core k)) (y : Site) :=
  A.filter fun x => (routeOf k x).site 0=y

theorem pendingHelper (e : Slice k A w j P .pending)
    (lo : 27 ≤ j+1) (hi : j+1+lag ≤ 32) (y : Site) :
    HelperSource w (j+1+lag) lag 0 1 k (fromSite k A y) := by
  refine ⟨hi,Nat.zero_le _,by decide,?_,?_,fun _ _ _ => by omega⟩
  · intro x hx z same
    obtain ⟨mem,eq⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨e.closed _ mem z same,(same.1 0 le_rfl).symm.trans eq⟩
  exact fun x hx z hz => (mem_filter.mp hx).2.trans (mem_filter.mp hz).2.symm



theorem releasedRate (e : Slice k A w j P (.released a₀ l rad paid)) :
    (Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit (.released a₀ l rad paid) : ℚ) * _root_.Uniform2754.OrderedAssign.Prefix.point (j+1) lag (.released a₀ l rad paid) =
      releaseRate lag (j+1+lag) (4*a₀+l+1) rad := by
  have pos := prepaidPos (e.freed a₀ l rad paid rfl).2.2.1
  rw [Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit,_root_.Uniform2754.OrderedAssign.Prefix.point,releaseRate,mul_div_cancel₀ _ pos.ne']

theorem pendingRate (lo : 27 ≤ j+1) :
    _root_.Uniform2754.OrderedAssign.Prefix.point (j+1) lag .pending=releaseRate lag (j+1+lag) 0 1 := by
  simp [_root_.Uniform2754.OrderedAssign.Prefix.point,releaseRate,Reentry.Partial.Ordered.units,show ¬ j+1+lag < 0+12 by omega,show ¬ j+1+lag < 0+16 by omega]
#print axioms HelperSource.populate
#print axioms releasedHelper
#print axioms pendingHelper
#print axioms releasedRate
#print axioms pendingRate
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
