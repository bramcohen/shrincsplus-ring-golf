import Uniform2754ChainRepairExposure
import Uniform2754ChainRepairOffset
import Uniform2754ChainRepairPulse
import Uniform2754ChainRepairSlots
import Uniform2754ChainRepairMarks
import Uniform2754ChainRepairFinish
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
    {v : Role} {r : Draw n} {u : ℕ}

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
    {v : DrawRanks n} {r : Draw n} {U T : Finset (Fin n)} {e : Plan.Key n}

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
variable {q z : ℕ} {i : Fin n} {b : Bucket n} {v : DrawRanks n}
    {r : Draw n} {T U : Finset (Fin n)} {e : Plan.Key n}

def central (a : Fin n → Contacts.Path) (w : Contacts.Path) (t : ℕ) (A : Finset (Fin n)) :=
  A.filter fun i => (a i).site t=w.site t

theorem carriedEq {a : Fin n → Contacts.Path} {w : Contacts.Path} {A : Finset (Fin n)}
    {t : ℕ} (all : Wide.Repair.centersAt (Event.path k ∘ b) (Event.path k x) t ⊆ A)
    (eq : ∀ i∈ A, Reentry.event (a i) w t =
      Reentry.event (Event.path k (b i)) (Event.path k x) t) :
    central a w t A=Wide.Repair.centersAt (Event.path k ∘ b) (Event.path k x) t := by
  ext i
  have same (h : i∈A) : (a i).site t=w.site t ↔
      (Event.path k (b i)).site t=(Event.path k x).site t := by
    rw [←startEq _ _ ((a i).dir t) (w.dir t),←startEq _ _ ((Event.path k (b i)).dir t)
      ((Event.path k x).dir t)]
    exact iff_of_eq (congrArg (fun z : Reentry.Event => z.central=true) (eq i h))
  constructor
  · intro u
    obtain ⟨m,p⟩ := mem_filter.mp u
    exact mem_filter.mpr ⟨mem_univ _,(same m).mp p⟩
  intro u
  exact mem_filter.mpr ⟨all u,(same (all u)).mpr (mem_filter.mp u).2⟩

theorem mainCenters (l : B=28 ∨ B=32) (fit : viable q z B k x b e.1)
    (h : (s=28 ∧ B=28) ∨ s=32)
    (u : U=used B k x b T e.1)
    (y : e.2.1.1=readBits x B (46-B))
    (ch : ∀ i∈U, Timing.chosen k B x b e.1 i (e.2.1.2 i))
    (scoreOne : score U e.2.1 r=1) :
    let A := Wide.Repair.direct k b x s
    central (wire B r e) (target B r) s A =
      Wide.Repair.centersAt (Event.path k ∘ b) (Event.path k x) s ∧
    central (wire B r e) (target B r) (s+4) A =
      Wide.Repair.centersAt (Event.path k ∘ b) (Event.path k x) (s+4) := by
  have copied (i) (p : i∈Wide.Repair.direct k b x s) : ∀ t,s≤t → t < s+4 →
      Reentry.event (wire B r e i) (target B r) t=
      Reentry.event (Event.path k (b i)) (Event.path k x) t := by
    have a : i∈U := by
      rw [u,used]
      rcases h with ⟨rfl,rfl⟩|rfl
      · rw [if_pos rfl]
        exact mem_union.mpr (Or.inr (mem_union.mpr (Or.inl p)))
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_union.mpr (Or.inl p)))))
    have f := seen (ne_zero_of_eq_one scoreOne)
    exact events (r:=r) l fit (ch _ a) h p (f.2 i a) (y ▸ f.1)
  refine ⟨carriedEq incoming (fun i p => copied i p _ le_rfl (by omega)),?_⟩
  ext i
  have same (p : i∈Wide.Repair.direct k b x s) :
      (wire B r e i).site (s+4)=(target B r).site (s+4) ↔
      (Event.path k (b i)).site (s+4)=(Event.path k x).site (s+4) := by
    rw [←sameCenter,←sameCenter,←carry,←carry]
    unfold slot
    rw [copied i p (s+3) (by omega) (by omega)]
  constructor
  · intro v
    obtain ⟨p,m⟩ := mem_filter.mp v
    exact mem_filter.mpr ⟨mem_univ _,(same p).mp m⟩
  intro v
  exact mem_filter.mpr ⟨outgoing v,(same (outgoing v)).mpr (mem_filter.mp v).2⟩

theorem endCenters (l : B=28 ∨ B=32) (fit : viable q z B k x b e.1)
    (u : U=used B k x b T e.1) (p : Plan.pinned36 k x b T)
    (y : e.2.1.1=readBits x B (46-B))
    (ch : ∀ i∈U, Timing.chosen k B x b e.1 i (e.2.1.2 i))
    (scoreOne : score U e.2.1 r=1) :
    central (wire B r e) (target B r) 36 T =
      Wide.Repair.centersAt (Event.path k ∘ b) (Event.path k x) 36 := by
  apply carriedEq
  · intro i j
    obtain ⟨_,_,_,_,eq⟩ := p
    rw [eq]
    refine mem_filter.mpr ⟨mem_univ _,Or.inl ⟨0,?_⟩⟩
    have z : (Reentry.event (Event.path k (b i)) (Event.path k x) 36).central=true :=
      (startEq _ _ _ _).mpr (mem_filter.mp j).2
    intro p
    change Reentry.event (Event.path k (b i)) (Event.path k x) 36=.silent at p
    rw [p] at z
    contradiction
  intro i j
  have hi : i∈U := by rw [u];exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl j)))
  have d := seen (ne_zero_of_eq_one scoreOne)
  exact (pairing (r:=r) l fit (ch i hi) (d.2 i hi) (y ▸ d.1)).eventEq le_rfl (by decide)
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
