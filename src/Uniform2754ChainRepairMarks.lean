import Uniform2754ChainRepairPulse
import Uniform2754ChainRepairOrigins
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
variable {q z u : ℕ} {i : Fin n} {ys : OrderedOffers n} {b : Bucket n} {t : Wide.Ticket}

theorem tagHit {Y : Wide.Repair.Offer (Fin n)} (e : Wide.Repair.fits q z k b x s Y)
    (m : (i,t)∈Y.flatten) :
    t.keeps s (Event.path k (b i)) (Event.path k x) := by
  obtain ⟨L,h,f⟩ := List.mem_flatten.mp m
  exact e.2 L h (i,t) f

theorem chronology {j : Wide.Ticket}
    (a0 : j.keeps 28 a w) (a1 : t.keeps 32 a w) :
    28+j.d.val+1+j.j < 32+t.d.val+1+t.j := by
  obtain ⟨y,l,h,e⟩ := inGroup.hit a0
  obtain ⟨y',l',h',e'⟩ := inGroup.hit a1
  have p := size_pos j.j
  have v := size_pos t.j
  have x : markAt a w (28+j.d.val) j.j y := ⟨l,by omega,e⟩
  have z : markAt a w (28+j.d.val+1+(32+t.d.val-(28+j.d.val+1))) t.j y' := by
    rw [Nat.add_sub_of_le (by omega : 28+j.d.val+1≤32+t.d.val)]
    exact ⟨l',by omega,e'⟩
  have a := (laterOuter x j.small (by omega) z (by omega)).1
  have b := j.small
  omega

theorem stampTime {Y : Wide.Repair.Offer (Fin n)} (fit : Wide.Repair.fits q z k b x s Y)
    (h : Timing.onTime k x b s Y i u) (m : (i,t) ∈ Y.flatten) :
    u=s+t.d.val+1+t.j := by
  have b : i ∈ marksOf Y := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,m,rfl⟩)
  rw [Timing.onTime,if_neg (fun d => disjoint_left.mp fit.shape.1 d b)] at h
  obtain ⟨j,hm,e⟩ := h
  have eq : (i,j)=(i,t) := List.inj_on_of_nodup_map fit.1.distinct.1 hm m rfl
  cases eq
  exact e

theorem before28 (fit : viable q z 28 k x b ys) (h : Timing.whenPaid k 28 x b ys i u)
    (m : (i,t) ∈ ys.1.flatten) : u=28+t.d.val+1+t.j := by
  have b : i ∈ marksOf ys.1 := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,m,rfl⟩)
  have a := fit.2
  rw [if_pos rfl] at a
  rw [Timing.whenPaid,if_pos ⟨rfl,mem_union.mpr (Or.inr b)⟩] at h
  exact stampTime a h m

theorem before32 (fit : viable q z B k x b ys) (h : Timing.whenPaid k B x b ys i u)
    (m : (i,t) ∈ ys.2.flatten) : u≤32+t.d.val+1+t.j := by
  have mb : i ∈ marksOf ys.2 := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,m,rfl⟩)
  rw [Timing.whenPaid] at h
  split at h
  · rename_i a
    have v := fit.2
    rw [if_pos a.1] at v
    rw [Timing.onTime] at h
    split at h
    · have j := h.2.1
      omega
    obtain ⟨j,hm,rfl⟩ := h
    exact (chronology (tagHit v hm) (tagHit fit.1 m)).le
  rw [if_pos (show i∈paidHere k x b 32 ys.2 from mem_union.mpr (Or.inr mb))] at h
  exact (stampTime fit.1 h m).le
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
variable {q z : ℕ} {i : Fin n} {ys : OrderedOffers n} {b : Bucket n}
    {t : Wide.Ticket} {v : Role} {r : Draw n} {U : Finset (Fin n)}
    {e : Plan.Key n} {d : DrawRanks n}

def wire (B : ℕ) (r : Draw n) (e : Plan.Key n) (i : Fin n) :=
    simulated B (r.2 i) (e.2.1.2 i)

theorem tagSimulation (l : B≤ s) (m : s+4≤36)
    (p : contact k B x (b i) v) (h : t.keeps s (Event.path k (b i)) (Event.path k x))
    (c : B+v.lag≤ s+t.d.val+1+t.j)
    (ca : exposes v.bits (r.2 i) ≠ 0) (ta : exposes (readBits x B (46-B)) r.1 ≠ 0) :
    t.keeps s (simulated B (r.2 i) v) (target B r) := by
  have y : tracks k ((Event.path k x).site B) B v (b i) := ⟨p.1.2.1,p.2⟩
  exact copies.group (by omega) (followsTarget (r:=r) k ta (by omega) (by omega))
    (siteSame y ca c (by have := t.small;omega)) h

theorem marks32 (l : B=28 ∨ B=32) (h : Plan.realizedRow q z B k U d e)
    (scoreOne : score U e.2.1 r = 1) (m : (i,t) ∈ e.1.2.flatten) :
    t.keeps 32 (wire B r e i) (target B r) := by
  obtain ⟨x,b,T,_,_,fit,u,_,_,ta,ch,_⟩ := h
  have iU : i∈U := by
    rw [u]
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_union.mpr
      (Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,m,rfl⟩)))))))
  have a := seen (ne_zero_of_eq_one scoreOne)
  have p := (ch i iU).2.1
  exact tagSimulation (r:=r) (by omega) (by decide) p.2 (tagHit fit.1 m)
    (before32 fit p.1 m) (a.2 i iU) (ta ▸ a.1)

theorem marks28 (h : Plan.realizedRow q z 28 k U d e)
    (scoreOne : score U e.2.1 r = 1) (m : (i,t) ∈ e.1.1.flatten) :
    t.keeps 28 (wire 28 r e i) (target 28 r) := by
  obtain ⟨x,b,T,_,_,fit,u,_,_,ta,ch,_⟩ := h
  have iU : i∈U := by
    rw [u,used,if_pos rfl]
    exact mem_union.mpr (Or.inr (mem_union.mpr
      (Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,m,rfl⟩)))))
  have a := seen (ne_zero_of_eq_one scoreOne)
  have p := (ch i iU).2.1
  have y := fit.2
  rw [if_pos rfl] at y
  exact tagSimulation (r:=r) le_rfl (by decide) p.2 (tagHit y m)
    (before28 fit p.1 m).le (a.2 i iU) (ta ▸ a.1)
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
