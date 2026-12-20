import Uniform2754IncompletePrefixLayout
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

namespace Stem.Layout

abbrev Draw (q : ℕ) := (Bucket q × Ticket) × (Site × Bool)

def anchor (x : Draw q) : FrameOf := ⟨x.2.1,x.2.2⟩

def runs (j : Fin 44) (k : Fin 3) (L q : ℕ) :=
  univ.filter fun x : Draw q => runAt j k L (anchor x) x.1

def select (x : ↥(runs j k L q)) : Layout q :=
  (existsFit (mem_filter.mp x.property).2).choose

def catalog (j : Fin 44) (k : Fin 3) (L q : ℕ) :=
  (runs j k L q).attach.image (fun x => select (j:=j) (k:=k) (L:=L) x)

theorem represented {z : Bucket q × Ticket} {w : FrameOf} (e : runAt j k L w z) :
    ∃ d ∈ catalog j k L q, d.Fits j k L w z := by
  let x : ↥(runs j k L q) := ⟨(z,w.site,w.reverse),mem_filter.mpr ⟨mem_univ _,e⟩⟩
  exact ⟨select x,mem_image.mpr ⟨x,mem_attach _ x,rfl⟩,
    (existsFit (mem_filter.mp x.property).2).choose_spec⟩

theorem realized {d : Layout q} (m : d ∈ catalog j k L q) :
    ∃ z w, runAt j k L w z ∧ d.Fits j k L w z := by
  obtain ⟨x,_,rfl⟩ := mem_image.mp m
  have h := (mem_filter.mp x.property).2
  exact ⟨_,_,h,(existsFit h).choose_spec⟩

#print axioms represented
#print axioms realized
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
