import Uniform2754ChainRepairTerminal
import Uniform2754ChainRepairTiming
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

namespace Plan
variable {q z j : ℕ} {b : Bucket n} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)

theorem extractAnchored (l : B=28 ∨ B=32) (p : d.permit s x b) (hq : n ≤ q)
    (v : Wave.valid q z) :
    ∃ (a : ↥s ↪ Fin n) (T : Finset (Fin n)), pinned36 k x b T ∧
      Wide.Repair.Pays (fun ys => viable q z B k x b ys ∧ ∃ u, d.paid B x b (used B k x b T ys) u a)
        (shares q z B k x b) := by
  obtain ⟨h,a,ha⟩ := d.serveFull p
  obtain ⟨T,t,e⟩ := anchor h
  obtain ⟨L,lv,sm⟩ := viablePays (B:=B) h hq v
  refine ⟨a,T,e,L,?_,sm⟩
  intro ys hy
  obtain ⟨u,c⟩ := lv ys hy
  have val (j) (hj : j ∈ used B k x b T ys) :
      visible B (Event.path k x) (Event.path k (b j)) := by
    rcases mem_union.mp hj with h₁|h₁
    · rcases mem_union.mp h₁ with z|z
      · exact captured e (by omega) j z
      exact paidVisible (by omega) (by decide) u.1 z
    have r := u.2
    split at h₁
    · rename_i eq
      rw [if_pos eq] at r
      exact paidVisible eq.le (by decide) r h₁
    simp at h₁
  have aux (j : Fin n) : ∃ w,j ∈ used B k x b T ys →
      allowed B w ∧ visit k B ⟨(Event.path k x).site B,false⟩ w (b j) := by
    by_cases hj : j ∈ used B k x b T ys
    · obtain ⟨w,h⟩ := read (by omega) (val j hj)
      exact ⟨w,fun _ => h⟩
    exact ⟨⟨0,0,[]⟩,fun e => (hj e).elim⟩
  choose w hw using aux
  exact ⟨⟨u,w,t.mono (subset_union_left.trans subset_union_left),h,hw,ha⟩,c⟩
end Plan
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

namespace Timing
variable {q z : ℕ} {b : Bucket n} {i : Fin n} {ys : OrderedOffers n}

def accepts (k : Fin 3) (B : ℕ) (x : Ticket) (b : Bucket n)
    (ys : OrderedOffers n) (i : Fin n) (v : Role) :=
  whenPaid k B x b ys i (B+v.lag) ∧ contact k B x (b i) v

def chosen (k : Fin 3) (B : ℕ) (x : Ticket) (b : Bucket n)
    (ys : OrderedOffers n) (i : Fin n) (v : Role) :=
  accepts k B x b ys i v ∧
    (∀ u,accepts k B x b ys i u → v.lag ≤ u.lag) ∧
    ∀ u,accepts k B x b ys i u → v.lag=u.lag → v.offset.natAbs ≤ u.offset.natAbs

theorem existsChosen (l : B=28 ∨ B=32) {T : Finset (Fin n)}
    (cont : Plan.pinned36 k x b T) (v : viable q z B k x b ys) (m : i∈used B k x b T ys) :
    ∃ w,chosen k B x b ys i w := by
  obtain ⟨a,p,e⟩ := position l cont v m
  obtain ⟨w,hw,c⟩ := readAt e
  have y : ∃ u : ℕ,∃ v, accepts k B x b ys i v ∧ v.lag=u :=
    ⟨_,w,⟨by rw [hw];exact p,c⟩,rfl⟩
  have t : ∃ o : ℕ,∃ v,accepts k B x b ys i v ∧ v.lag=Nat.find y ∧ v.offset.natAbs=o := by
    obtain ⟨w,e,z⟩ := Nat.find_spec y
    exact ⟨_,w,e,z,rfl⟩
  obtain ⟨u,e,hv,f⟩ := Nat.find_spec t
  refine ⟨u,e,?_,?_⟩
  · intro t m
    rw [hv]
    exact Nat.find_min' y ⟨t,m,rfl⟩
  intro r m eq
  rw [f]
  exact Nat.find_min' t ⟨r,m,eq.symm.trans hv,rfl⟩

theorem unique {v w : Role} (h : chosen k B x b ys i v)
    (m : chosen k B x b ys i w) : v=w := by
  have l := le_antisymm (h.2.1 w m.1) (m.2.1 v h.1)
  have q := le_antisymm (h.2.2 w m.1 l) (m.2.2 v h.1 l.symm)
  have vo : 0≤v.offset := by
    rcases h.1.2.1.2.2 with a|a <;> omega
  have wo : 0≤w.offset := by
    rcases m.1.2.1.2.2 with a|a <;> omega
  have c : v.offset=w.offset := by omega
  have eq : v.bits.length=w.bits.length := by
    have a := h.1.2.1.2.1
    have b := m.1.2.1.2.1
    omega
  have z := h.1.2.2.2
  rw [l] at z
  have u := turnUnique eq z m.1.2.2.2
  cases v; cases w; congr
end Timing

namespace Plan
variable {q z j : ℕ} {b : Bucket n} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)

theorem timedExtraction (l : B=28 ∨ B=32) (p : d.permit s x b) (hq : n ≤ q)
    (v : Wave.valid q z) :
    ∃ (a : ↥s ↪ Fin n) (T : Finset (Fin n)), pinned36 k x b T ∧
      Wide.Repair.Pays (fun ys => viable q z B k x b ys ∧
        ∃ u, d.paid B x b (used B k x b T ys) u a ∧
          ∀ i∈used B k x b T ys,Timing.chosen k B x b ys i (u i))
        (shares q z B k x b) := by
  obtain ⟨a,T,e,L,lv,sm⟩ := d.extractAnchored l p hq v
  refine ⟨a,T,e,L,?_,sm⟩
  intro ys hy
  obtain ⟨⟨m,v,t⟩,lo⟩ := lv ys hy
  have localRole (j : Fin n) : ∃ u,j ∈ used B k x b T ys → Timing.chosen k B x b ys j u := by
    by_cases hj : j ∈ used B k x b T ys
    · obtain ⟨w,h⟩ := Timing.existsChosen l e m hj
      exact ⟨w,fun _ => h⟩
    exact ⟨⟨0,0,[]⟩,fun e => (hj e).elim⟩
  choose u hu using localRole
  exact ⟨⟨m,u,⟨t.1,t.2.1,fun j hj => (hu j hj).1.2,t.2.2.2⟩,hu⟩,lo⟩
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
