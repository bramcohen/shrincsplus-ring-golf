import Uniform2754IncompletePrefixRankMarks
import Uniform2754IncompletePrefixSameMark
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout

def endpoint (o : Outline) (a : ℕ) : Spot :=
  let s := candidates o a
  let i := s.sup Prod.fst
  (i,((s.filter (fun z => z.1 = i)).sup (fun z => z.2.toNat) : ℕ))

theorem endpointEq (d : ↥(catalog j k L q)) {i : Fin q} (own : i ∈ (plain d).old) :
    endpoint (outline (plan d)) ((plain d).old.idxOf i) = lastSpot d i := by
  let m := latest (plain d).marks i
  let s := candidates (outline (plan d)) ((plain d).old.idxOf i)
  obtain ⟨hm,key,high⟩ := latestSpec (plain d).marks own
  have mem : (m.i,m.x) ∈ s := (rankMarks d own _).mpr ⟨m,hm,key,rfl⟩
  have level : s.sup Prod.fst = m.i := by
    refine le_antisymm (Finset.sup_le ?_) (Finset.le_sup (f:=Prod.fst) mem)
    intro z hz
    obtain ⟨b,hb,e,rfl⟩ := (rankMarks d own z).mp hz
    exact high b hb e
  have only : s.filter (fun z => z.1 = m.i) = {(m.i,m.x)} := by
    ext z
    rw [mem_singleton,mem_filter]
    constructor
    · rintro ⟨hz,eq⟩
      obtain ⟨b,hb,e,rfl⟩ := (rankMarks d own z).mp hz
      exact Prod.ext eq (sameMark d hb hm (e.trans key.symm) eq)
    rintro rfl
    exact ⟨mem,rfl⟩
  have nn : 0 ≤ m.x := ((fitsSample d).allowed m hm).2.1
  change (s.sup Prod.fst,(((s.filter (fun z => z.1 = s.sup Prod.fst)).sup
    (fun z => z.2.toNat) : ℕ) : ℤ)) = (m.i,m.x)
  rw [level,only,Finset.sup_singleton,Int.toNat_of_nonneg nn]

#print axioms endpointEq
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
