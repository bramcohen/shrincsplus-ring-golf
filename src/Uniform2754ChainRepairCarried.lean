import Uniform2754ChainRepairFinish
import Uniform2754ChainRepairEvidence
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
#print axioms mainCenters
#print axioms endCenters
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

