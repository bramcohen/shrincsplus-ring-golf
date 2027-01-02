import Uniform2754ChainRepairSlots
import Uniform2754ChainRepairMarks
import Uniform2754ChainRepairExposure
import Uniform2754ChainRepairOffset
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
section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins
variable {u t : ℕ}

theorem noPrior (h : lit (w.site s) s a u) (l : s+4≤36)
    (p : s≤t) (g : t<u) (r : u < s+4) : Reentry.event a w t=.silent := by
  by_contra m
  have d : ¬Models a w s .dark := by
    intro z
    have k := z.2 (t-s) (by omega)
    unfold slot at k
    rw [Nat.add_sub_of_le p] at k
    exact m k
  obtain ⟨v,f,_⟩ := directAt (a:=a) (w:=w) le_rfl l d (fun _ => rfl)
  have i : v≤t := le_of_not_gt fun y => m (f.2.2.2 _ p y)
  have zero (x : Site) (t : ℕ) : normal 0 s t x=x := by
    apply Fin.ext
    simp only [normal,siteAt,Fin.val_zero,Nat.cast_zero,mul_zero,sub_zero]
    omega
  have e := normalized (a':=a) (Timing.firstLit f l) le_rfl (by omega) (zero _ _).symm
  rw [zero] at e
  exact (ne_of_lt (i.trans_lt g)) (lit.unique e h)

#print axioms noPrior
end Coins
end

variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins
variable {q z : ℕ} {i : Fin n} {ys : OrderedOffers n} {b : Bucket n}
section
variable {v : Role} {r : Draw n} {u : ℕ}

theorem activeStart (l : B=28 ∨ B=32) (fit : viable q z B k x b ys)
    (h : Timing.whenPaid k B x b ys i u) (block : (s=28 ∧ B=28) ∨ s=32)
    (m : i∈Wide.Repair.direct k b x s) :
    u≤ s ∨ startsAt (Event.path k (b i)) (Event.path k x) s u := by
  rw [Timing.whenPaid] at h
  split at h
  · rw [Timing.onTime] at h
    split at h
    · rcases block with p|p
      · exact Or.inr (p.1.symm ▸ h)
      exact Or.inl (by have := h.2.1;omega)
    rename_i earlier frontier
    obtain ⟨t,a,v⟩ := h
    have marker : i∈marksOf ys.1 := List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,a,rfl⟩)
    rcases block with ⟨rfl,rfl⟩|rfl
    · exact (frontier m).elim
    have prior : B=28 := earlier.1
    subst B
    exact (Plan.sleeping fit marker m).elim
  rename_i prior
  have e : s=32 := block.resolve_left (fun a => prior ⟨a.2,
    mem_union.mpr (Or.inl (a.1 ▸ m))⟩)
  subst s
  rw [if_pos (show i∈paidHere k x b 32 ys.2 from mem_union.mpr (Or.inl m)),Timing.onTime,if_pos m] at h
  exact Or.inr h

theorem events (l : B=28 ∨ B=32) (fit : viable q z B k x b ys)
    (h : Timing.chosen k B x b ys i v) (block : (s=28 ∧ B=28) ∨ s=32)
    (m : i∈Wide.Repair.direct k b x s)
    (ca : exposes v.bits (r.2 i) ≠ 0) (ta : exposes (readBits x B (46-B)) r.1 ≠ 0)
    (t : ℕ) (lo : s ≤ t) (hi : t< s+4) :
    Reentry.event (simulated B (r.2 i) v) (target B r) t =
      Reentry.event (Event.path k (b i)) (Event.path k x) t := by
  have y : tracks k ((Event.path k x).site B) B v (b i) := ⟨h.1.2.1.2.1,h.1.2.2⟩
  have st : B≤ s := by omega
  have sh : s+4 ≤ 36 := by omega
  by_cases a : B+v.lag≤t
  · exact copies.event (by omega) (followsRole y ca a (by omega))
      (followsTarget (r:=r) k ta (by omega) (by omega))
  have f := (activeStart l fit h.1.1 block m).resolve_left (by omega)
  have j := f.2.1
  have g := normalized (a':=simulated B (r.2 i) v) (Timing.firstLit f sh)
    st (by omega) (siteSame y ca le_rfl (by omega))
  rw [←(followsTarget (r:=r) k ta st (by omega)).1] at g
  exact (noPrior g sh lo (by omega) j).trans (f.2.2.2 _ lo (by omega)).symm
#print axioms events
end

variable {v : DrawRanks n} {r : Draw n} {U T : Finset (Fin n)} {e : Plan.Key n}

structure block (q z s : ℕ) (v : DrawRanks n) (a : Fin n → Contacts.Path) (w : Contacts.Path)
    (A : Finset (Fin n)) (Y : Wide.Repair.Offer (Fin n)) : Prop where
  selected : Wide.Repair.schedule s q z (missed a w v A s) A Y
  direct : A ⊆ Wide.busy a w s
  marked : ∀ i t,(i,t)∈Y.flatten → t.keeps s (a i) w

theorem verified (l : B=28 ∨ B=32) (fit : viable q z B k x b e.1)
    (h : (s=28 ∧ B=28) ∨ s=32)
    (u : U=used B k x b T e.1)
    (y : e.2.1.1=readBits x B (46-B))
    (t : sameLate (B/4) x.2 v.1)
    (ch : ∀ i∈U, sameLate (B/4) (b i).2 (v.2 i) ∧
      Timing.chosen k B x b e.1 i (e.2.1.2 i))
    (scoreOne : score U e.2.1 r=1)
    {Y : Wide.Repair.Offer (Fin n)}
    (sel : Wide.Repair.fits q z k b x s Y)
    (markers : ∀ i t,(i,t)∈Y.flatten → t.keeps s (wire B r e i) (target B r)) :
    block q z s v (wire B r e) (target B r) (Wide.Repair.direct k b x s) Y := by
  have act (i) (p : i∈Wide.Repair.direct k b x s) : i∈U := by
    rw [u,used]
    rcases h with ⟨rfl,rfl⟩|rfl
    · rw [if_pos rfl]
      exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl p)))
    exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_union.mpr (Or.inl p)))))
  have p (i) (hi : i∈Wide.Repair.direct k b x s) : sameLate (B/4) (b i).2 (v.2 i) ∧
      ∀ t,s ≤ t → t < s+4 → Reentry.event (wire B r e i) (target B r) t =
        Reentry.event (Event.path k (b i)) (Event.path k x) t := by
    obtain ⟨a,c⟩ := ch i (act i hi)
    have g := seen (ne_zero_of_eq_one scoreOne)
    exact ⟨a,events (r:=r) l fit c h hi (g.2 i (act i hi)) (y ▸ g.1)⟩
  refine ⟨?_,?_,markers⟩
  · rw [gapsEq (by omega) t p]
    exact sel.1
  intro i m
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro quiet
  apply (mem_filter.mp m).2
  exact ⟨trivial,fun j hj => ((p i m).2 _ (Nat.le_add_right _ j) (by omega)).symm.trans (quiet.2 _ hj)⟩
#print axioms verified
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
