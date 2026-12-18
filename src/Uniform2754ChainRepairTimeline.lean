import Uniform2754ChainRepairPulse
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
#print axioms before32
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

