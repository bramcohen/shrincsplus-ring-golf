import Uniform2754IncompleteTerminalMarkerFee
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
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
namespace Terminal
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {k : Fin 3} {B : ℕ} {r : Ticket} {b : Bucket n} {s : Finset (Fin n)}
open _root_.Uniform2754.IncompleteRows (Roots)
variable {R : Roots} {a q j m : ℕ}
local instance : DecidableEq Role := Classical.typeDecidableEq _
set_option synthInstance.maxHeartbeats 140000

def tileAt (L : List Cover.Tile) (i : ℕ) := L[i]?.getD (0,0)

def plans (B j m : ℕ) :=
  (repairMenu j m).filter fun L => L.length = m ∧ ∀ i : Fin m,
    spotLag B j m ≤ j+1-B+(tileAt L i.val).1 ∧ j+1-B+(tileAt L i.val).1 ≤ 9

def variants (B : ℕ) (bs : List Bool) (j m : ℕ) (L : List Cover.Tile) :=
  Fintype.piFinset fun i : Fin m =>
    markerMenu B bs j (tileAt L i.val).1 (tileAt L i.val).2

theorem planMem {xs : List (Mark (Fin n))} (lo : 36 ≤ B) (hj : B ≤ j) (stop : j < 44)
    (h : repair k r b j xs) : xs.map forget ∈ plans B j xs.length := by
  refine mem_filter.mpr ⟨menuRepair h,List.length_map _,?_⟩
  intro i
  have eq : tileAt (xs.map forget) i.val = forget (xs.get i) := by
    simp [tileAt,i.isLt]
  rw [eq]
  exact spotDepth lo hj stop h (List.get_mem xs i)

theorem productBound (ok : Rates R) (ha : a ≤ 8) (flags : Fin m → Bool)
    (hr : ∀ i, flags i = true → 2 ≤ q ∧ q ≤ 28) (bs : List Bool)
    {L : List Cover.Tile} (h : L ∈ plans B j m) :
    (∑ v ∈ variants B bs j m L, ∏ i, unitFee (rates R a q 0) (flags i) (v i)) ≤
      ∏ i, quoteAt (rates R a q 0) (flags i) (spotLag B j m) := by
  let menus := fun i : Fin m => markerMenu B bs j (tileAt L i.val).1 (tileAt L i.val).2
  have z : (∏ i, ∑ v ∈ menus i, unitFee (rates R a q 0) (flags i) v) ≤
      ∏ i, quoteAt (rates R a q 0) (flags i) (spotLag B j m) := by
    refine prod_le_prod (fun i _ => sum_nonneg fun v _ => ?_) ?_
    · unfold unitFee
      split <;> positivity
    intro i _
    have g := (mem_filter.mp h).2.2 i
    exact markerBound ok ha _ (hr i) bs _ g.1 g.2
  rw [prod_univ_sum] at z
  exact z

#print axioms planMem
#print axioms productBound
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
