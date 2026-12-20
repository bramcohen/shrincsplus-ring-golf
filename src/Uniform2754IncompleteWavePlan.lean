import Uniform2754IncompleteWaveFraction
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
open _root_.Uniform2754.IncompleteSlots (Weight SPoly sone szero solve score row smul)

/-- The same policy applies to every inventory of a given list of classes.
The full branch enumerates counts up to its cutoff before inspecting any
individual inventory. -/
inductive Plan where
  | grant
  | fail
  | fractional (ws : List Weight) (v : ℕ)
  | full (w : Weight) (top : ℕ) (next : ℕ → Plan)

def Plan.price : Plan → SPoly
  | .grant => sone
  | .fail => szero
  | .fractional ws v => fraction ws v
  | .full w top next => fun j l e => ∑ m ∈ range (top+1),
      smul (row w m) (next m).price j l e

def limit (w : Weight) (v : ℤ) (L : ℕ) := min L ((v + w.w - 1) / w.w).toNat

def plan (pen : ℚ≥0) : List Weight → ℤ → ℕ → Plan
  | [], v, _ => if v ≤ 0 then .grant else .fail
  | w :: ws, v, L =>
    if v ≤ 0 then .grant
    else if (w.w * L : ℤ) < v then .fail
    else
      let top := limit w v L
      let value : ℚ≥0 := w.n * (if w.e then 11 / 1000 else 17 / 1000) + w.r / 2048 * pen
      let f := ∑ m ∈ range (top + 1),
        (solve pen ws (v - w.w * m) (L - m)).2 * value ^ m / m.factorial
      let c := _root_.Uniform2754.IncompleteSlots.score pen (_root_.Uniform2754.IncompleteSlots.unit (w :: ws) v.toNat)
      if c < min f 1 then .fractional (w :: ws) v.toNat
      else if 1 < f then .grant
      else .full w top (fun m => plan pen ws (v - w.w * m) (L - m))

theorem planPrice (pen : ℚ≥0) (ws : List Weight) (v : ℤ) (L : ℕ) :
    (plan pen ws v L).price = (solve pen ws v L).1 := by
  induction ws generalizing v L with
  | nil => simp only [plan,solve]; split <;> rfl
  | cons w ws ih =>
    rw [plan,solve]
    simp only [limit]
    split_ifs <;> first
      | rfl
      | exact funext fun j => funext fun l => funext fun e => fractionEq _ _ j l e
      | funext j l e; simp only [Plan.price,ih]

#print axioms planPrice
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
