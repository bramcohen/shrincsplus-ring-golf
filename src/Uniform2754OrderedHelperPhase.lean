import Uniform2754OrderedHelperSource
import Uniform2754OrderedSurvivorSlice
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

open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival
variable {A : Finset (Core k)} {j i : ℕ}

def phase (k : Fin 3) (A : Finset (Core k)) (w : Contacts.Path) (t lag i : ℕ) :=
  A.filter fun x => Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival.piece (routeOf k x) w t lag i

theorem phaseCost (e : Slice k A w j P .centered)
    (short : lag≤3) (hi : j+1+lag≤32) :
    ((phase k A w (j+1) lag i).card : ℚ) ≤ P / 2^depth lag i :=
  paidLive e (filter_subset ..) short (by omega) (fun _ hx => (mem_filter.mp hx).2)

theorem phaseClosed (e : Slice k A w j P .centered) :
    Closed (routeOf k) (phase k A w (j+1) lag i) (j+1+depth lag i) := by
  intro x hx z pre
  obtain ⟨mem,hit⟩ := mem_filter.mp hx
  apply mem_filter.mpr
  constructor
  · apply e.closed x mem z
    change Reentry.Paired.Forest.Prefix (j+1) (routeOf k x) (routeOf k z)
    exact ⟨fun t ht => pre.1 t (by omega),fun t ht => pre.2 t (by omega)⟩
  exact (pre.1 _ le_rfl).symm.trans hit

theorem siblingReleased {a : Contacts.Path} (hit : a.site (date+1) = Sibling w date) :
    Released a w (date+1) 1 := by
  have h := Contacts.normalRelease (unitTape a) w (t:=date) (h:=()) hit
  refine ⟨1 * (1-2*(w.dir date).toNat),h,?_,?_,?_⟩ <;> cases w.dir date <;> decide

theorem phaseLeft (e : Slice k A w j P .centered) (early : i < lag)
    (hi : j+1+lag≤32) :
    HelperSource w (j+1+lag) lag (j+1+depth lag i) 1 k (phase k A w (j+1) lag i) := by
  have hit (x) (hx : x∈phase k A w (j+1) lag i) :=
    show (routeOf k x).site (j+1+depth lag i)=Sibling w (j+1+i) from by
      have v := (mem_filter.mp hx).2
      simpa only [Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival.piece,Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival.target,
        if_pos early] using v
  refine ⟨hi,by unfold depth;omega,by decide,phaseClosed e,
    fun x hx y hy => (hit x hx).trans (hit y hy).symm,?_⟩
  intro x hx _
  have same := hit x hx
  rw [depth,min_eq_right early,←Nat.add_assoc] at same ⊢
  exact siblingReleased same

theorem phaseRate (short : lag≤3) :
    releaseRate lag (j+1+lag) (j+1+depth lag i) 1 = 2/2048 := by
  have bound : j+1+lag < j+1+depth lag i+12 := by omega
  norm_num [releaseRate,Reentry.Partial.Ordered.units,bound,Reentry.Partial.Ordered.tag]

theorem phaseStayed (e : Slice k A w j P .centered) (hi : j+1+lag≤32) :
    ∃ U,stable U ∧ Release (w.site 0) 0 (j+1+lag) (j+1+lag) (routeOf k)
      (phase k A w (j+1) lag lag) U ∧
      (∀ x∈U,(play x).site (j+1+lag)=(shiftGoal w).site (j+1+lag)) ∧ (U.card:ℚ)=2^46 := by
  let s := j+1+lag
  let y := (shiftGoal w).site s
  have bound : s+0≤44 := by unfold s;omega
  have closed := phaseClosed (lag:=lag) (i:=lag) e
  rw [depth,min_eq_left (Nat.le_succ _)] at closed
  have fixed (x) (hx : x∈phase k A w (j+1) lag lag) :
      AnyCut.normal (w.site 0) 0 s ((routeOf k x).site s)=y := by
    have site : (routeOf k x).site s=w.site s := by
      simpa [Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival.piece,depth,Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Continuing.Survival.target,s]
        using (mem_filter.mp hx).2
    rw [site]
    exact (targetOrigin w (B:=0) (Nat.zero_le s) bound).site.symm
  obtain ⟨U,st,r,_,loc,count⟩ := singleSiteSupply (w:=w) (date:=s) y le_rfl hi
    (closedSparse (d:=s) bound closed) fixed
  exact ⟨U,st,r,loc,by rw [count,Nat.cast_pow,Nat.cast_ofNat]⟩
#print axioms phaseCost
#print axioms phaseLeft
#print axioms phaseRate
#print axioms phaseStayed
end Offers
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
