import Uniform2754IncompletePrefixTrace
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
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Forest
variable {f : FrameOf} {p : Tapes (Fin q)} {h b : ℕ} {g d l r N : ℤ} {xs : List (Mark (Fin q))}

theorem projectSteps (path : Many.Steps (Many.fields f p t h g) d N l r xs) :
    Many.Steps (arcs g h) d N l r (xs.map project) := by
  induction path with
  | done stop => exact .done stop
  | take live ok before join adv _ ih =>
    exact .take live ((slotsMem _).mpr ⟨ok.1,ok.2.1,ok.2.2.1⟩) before join adv ih

theorem rescale (tr : ((Many.fields f p t h g).clip (g*size h-d)).Trail d (g*size h-d) (-1) 0 xs)
    (le : b ≤ h) (early : ∀ z ∈ (xs.map project).toFinset, z.1 < b) :
    Many.Steps (arcs g b) (d / size (h-b)) (g*size b) (-1) 0 (xs.map project) := by
  have fit : d ≤ g*size h := by
    by_contra bad
    have neg : g*size h-d < 0 := by omega
    have aux {ys : List (Mark (Fin q))} {e l r : ℤ}
        (a : ((Many.fields f p t h g).clip e).Trail d e l r ys) : r ≤ e := by
      cases a with
      | done => exact le_rfl
      | take u _ _ => exact (lt_min_iff.mp u.2.2).1.le
    exact neg.not_ge (aux tr)
  refine projectSteps (Many.rescale le fit tr ?_)
  intro m hm
  exact early (project m) (List.mem_toFinset.mpr (List.mem_map.mpr ⟨m,hm,rfl⟩))

#print axioms rescale
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
