import Uniform2754IncompletePrefixAttach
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

open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.Layout

theorem markerTie {f : FrameOf} {p : Tapes (Fin q)} {i : ℕ} {a : Fin q} {x y : ℤ}
    (hx : f.marker p t i x a) (hy : f.marker p t i y a) (hi : i < 11) : x = y := by
  have lim := size_mono (show i ≤ 10 by omega)
  change size i ≤ 1024 at lim
  obtain ⟨u,v,g⟩ := hx
  obtain ⟨w,z,h⟩ := hy
  unfold FrameOf.atSite Geometry.same at g h
  omega

theorem sameMark (d : ↥(catalog j k L q)) {m n : Cover.Mark (Fin q)}
    (hm : m ∈ d.val.marks) (hn : n ∈ d.val.marks) (key : m.key = n.key)
    (level : m.i = n.i) : m.x = n.x := by
  have ok := fitsSample d
  have a := (ok.allowed m hm).2
  rw [key,level] at a
  exact markerTie a (ok.allowed n hn).2 (ok.allowed n hn).1

#print axioms sameMark
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
