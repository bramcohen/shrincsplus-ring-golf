import Uniform2754IncompleteWaveForced
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
variable {k : Fin 3} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}

theorem incomingOrdinary {i : Fin n} (m : i ∈ incoming k r b) :
    Terminal.ordinary 36 k r (b i) := by
  refine ⟨36,le_rfl,by decide,?_⟩
  have a := (sameCenter (Event.path k (b i)) (Event.path k r) 36 0).mpr (mem_filter.mp m).2
  change (Reentry.event (Event.path k (b i)) (Event.path k r) 36).central = true at a
  intro h
  rw [h] at a
  contradiction

namespace Forced
variable (ok : Forced k r b s)
include ok

theorem guard :
    ∃ t ⊆ survivor k r b s, t.card + (newcomer k r b s).card ≤ 4 ∧
      guards k r b (t ∪ newcomer k r b s) := by
  obtain ⟨u,sub,h,inc⟩ := ok.core
  obtain ⟨t,ht,a,g⟩ := chooseGuard le_rfl h
  have e : newcomer k r b s = newcomer k r b u := by
    ext i
    simp only [newcomer,mem_filter]
    exact ⟨fun ⟨m,f⟩ => ⟨inc (mem_sdiff.mpr ⟨m,fun z =>
      freshQuietAt le_rfl f (incomingOrdinary z)⟩),f⟩,fun ⟨m,f⟩ => ⟨sub m,f⟩⟩
  rw [e]
  exact ⟨t,fun i hi => mem_filter.mpr
    ⟨sub (mem_filter.mp (ht hi)).1,(mem_filter.mp (ht hi)).2⟩,a,g⟩

theorem priorEq {x : Fin n → Choice} (m : modelsAt k r b s 36 x) :
    prior s x false = incoming k r b := by
  ext i
  simp only [prior,incoming,mem_filter,mem_univ,true_and]
  exact ⟨fun ⟨h,v⟩ => (boundary (m i h)).1.mp v,
    fun e => by
      have h := ok.keep (mem_filter.mpr ⟨mem_univ i,e⟩)
      exact ⟨h,(boundary (m i h)).1.mpr e⟩⟩

#print axioms guard
#print axioms priorEq
end Forced
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
