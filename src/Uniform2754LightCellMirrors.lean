import Uniform2754LightSharedCells
import Uniform2754LightNearInputs

/-! UNTESTED. The packed window check needs one cold mirror, one
pair of near lanes and indexed weight and fee bounds. The lane
functions are shared by all four owners. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Reuse WideFinal
noncomputable section
set_option maxHeartbeats 3200000

structure CellMirrors where
  cold : Window → ℕ → ℕ → ℕ
  hot : Window → ℕ → ℕ → ℕ
  quiet : Window → ℕ → ℕ → ℕ
  weight : Fin 4 → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  fee : Fin 4 → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ

namespace CellMirrors

def inputs (M : CellMirrors) (q : ℕ) (d : Fin 4) (v : Window) (e l : ℕ) : NearInputs :=
  let z := WideFinal.advance v e l
  ⟨M.hot (nearWindow z), M.quiet (nearWindow z), M.weight d v.k e l, M.fee d (q-z.k)⟩

def price (M : CellMirrors) (q : ℕ) (inc fst : Bool) (d : Fin 4)
    (v : Window) (e l a j : ℕ) :=
  let n := v.k+e+l
  ((M.inputs q d v e l).guarded q (q-n) (e+l) inc fst d).price n (q-n) v.x a j

def shared (M : CellMirrors) (q : ℕ) (inc fst : Bool) : SharedCells :=
  let p := M.price q inc fst
  ⟨M.cold, fun v e l a j => p 0 v e l a j + p 1 v e l a j,
    fun v e l a j => p 2 v e l a j + p 3 v e l a j⟩

structure Valid (M : CellMirrors) (T : FeeTable) (i : Fin 3) (q : ℕ) (inc fst : Bool) : Prop where
  cold : ∀ z : Window, z.k+z.x ≤ q → ∀ a j, a ≤ 25 → a+j+z.x ≤ q-z.k →
    coldRows q 0 z 0 0 a j ≤ M.cold z a j
  lanes : ∀ z : Window, nearWindow z = z → z.k+z.x ≤ q → ∀ t k, t ≤ 25 → t+k ≤ z.x →
    hotRows q 0 z 0 0 t k ≤ M.hot z t k ∧ quietRows q 0 z 0 0 t k ≤ M.quiet z t k
  weight : ∀ (d : Fin 4) k e l, k+e+l ≤ q → ∀ s ≤ k+e+l, ∀ m < 16,
    let mask := LightMaskList.maskOf m
    let due := Partial.due inc d mask
    let b := q-(k+e+l)
    d ∈ mask → (fst = false ∨ due.Nonempty) →
    s+b+due.card ≤ q → due.card*2 ≤ e+l → e+l < 26+due.card*2 →
    WideFinal.weight 5 (Event.width i) k (fun t => if t then l else e)
      q b (e+l) s due mask ≤ M.weight d k e l s m
  fee : ∀ (d : Fin 4) b s, s+b ≤ q → ∀ m < 16, d ∈ LightMaskList.maskOf m →
    ∀ p y D gap, p ≤ 25 → y ≤ p → gap+p+D ≤ b →
      T d (LightMaskList.maskOf m) b s p y D gap ≤ M.fee d b s m p y D gap

theorem Valid.window {M : CellMirrors} {T : FeeTable} {i : Fin 3} {q : ℕ} {inc fst : Bool}
    (ok : M.Valid T i q inc fst) (w : Window) :
    ValidWindowBounds T i q inc fst w ((M.shared q inc fst).atRow q w) := by
  refine sharedCells_valid (M.shared q inc fst) T i q inc fst w ok.cold ?_
  intro v _ e l active a j cap fit
  have bound (d : Fin 4) :
      tableJ T i q inc fst v e l d a j ≤ M.price q inc fst d v e l a j := by
    refine tableJ_le_guardedPrice T i q inc fst v e l d a j (M.inputs q d v e l) ?_ ?_
    · intro t ht k hk
      rw [hotRows_nearWindow, quietRows_nearWindow]
      exact ok.lanes (nearWindow (WideFinal.advance v e l)) rfl
        (show v.k+e+l+v.x ≤ q by omega) t k (by omega) (show t+k ≤ v.x by omega)
    · intro s hs m hm
      dsimp only
      intro hd sel hs' lo hi
      refine ⟨ok.weight d v.k e l (by omega) s hs m hm hd sel hs' lo hi, ?_⟩
      intro t ht k hk y hy
      exact ok.fee d (q-(v.k+e+l)) s (by omega) m hm hd (a+t) y (j+k)
        (q-(v.k+e+l)-v.x-a-j) (by omega) (by omega) (by omega)
  exact ⟨Nat.add_le_add (bound 0) (bound 1), Nat.add_le_add (bound 2) (bound 3)⟩

#print axioms Valid.window
end CellMirrors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
