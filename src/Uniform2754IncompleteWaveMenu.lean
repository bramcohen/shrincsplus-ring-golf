import Uniform2754IncompleteWaveAccept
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
open _root_.Uniform2754.IncompleteSlots (Weight)
open _root_.Uniform2754.IncompleteSlots.Policy (Stock)

def shares (ws : List Weight) (ns : List ℕ) (v : ℕ) : ℚ≥0 :=
  ((ws.zip ns).map fun x => portion x.1 v * x.2).sum

def Plan.mass : Plan → List ℕ → ℚ≥0
  | .grant, _ => 1
  | .fail, _ => 0
  | .fractional ws v, ns => shares ws ns v
  | .full _ _ _, [] => 0
  | .full _ top next, a::ns =>
      ∑ m ∈ range (top+1), if m ≤ a then (next m).mass ns else 0

theorem stockZip (s : Stock) : (s.map Prod.fst).zip (s.map Prod.snd) = s := by
  induction s with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem Accept.mass {p : Plan} {s : Stock} (h : Accept p s) :
    1 ≤ p.mass (s.map Prod.snd) := by
  induction h with
  | grant => exact le_rfl
  | split s v pos enough =>
    rw [Plan.mass,shares,stockZip]
    exact enough
  | @take w a m top s next fits listed tail ih =>
    rw [List.map_cons,Plan.mass]
    refine le_trans ?_ (single_le_sum (fun _ _ => zero_le)
      (mem_range.mpr (Nat.lt_succ_of_le listed)))
    rw [if_pos fits]
    exact ih

#print axioms Accept.mass
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
