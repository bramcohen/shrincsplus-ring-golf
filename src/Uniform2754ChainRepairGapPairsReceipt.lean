import Uniform2754ChainRepairGapPairsRoot
import Uniform2754ChainRepairGapPairsPortfolio
import Uniform2754ChainRepairGapPairsTail
import Uniform2754ChainRepairGapWholeCost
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


namespace Forest
open Paired.Forest
variable {j : ℕ} {i : Fin 63} {b : Fin 11} {c : ℕ}

def allKeys (n : ℕ) (k : Fin 3) (j : ℕ) (i : Fin 63) (T : Finset Layout) :=
  ∀ y∈starts i,∀ x,∀ xs∈choices n j i k x y,(y,xs.map SheetMass.bare)∈T

theorem coveredBy {J : Type} {T : Finset Layout} (F : Roster n k j i J)
    (keys : allKeys n k j i T) (z : Row F) : key F z∈T := by
  obtain ⟨_,h,x,_,m⟩ := spec F z
  exact keys _ h x _ m

def emptyRoster (n : ℕ) (k : Fin 3) (hj : j < 26)
    (w : WindowPlan j i) (hw : w.depth ≤ 11) : Roster n k j i Empty :=
  ⟨∅,Empty.elim,w,hj,hw⟩

def Receipt (n : ℕ) (k : Fin 3) (hj : j < 26) (w : WindowPlan j i) (hw : w.depth ≤ 11)
    (l : ℕ) (M : ℕ → ℚ) (q : ℚ) :=
  ∃ (R : ℕ) (p : ℚ) (T : Finset Layout) (b : Layout → ℕ → Spot → ℚ) (V : Finset Spot → ℚ),
    let F := emptyRoster n k hj w hw
    0 ≤ p ∧ Plan.residualTest n j w R p ∧ allKeys n k j i T ∧
    4*(R:ℤ) ≤ w.width*size w.depth ∧ (∀ s∈T,∀ k u,0 ≤ b s k u) ∧
    (∀ s∈Grouped.smallSets (geometry F) R,Plan.localPrice n j l s (V s)) ∧
    (∀ s∈Grouped.smallSets (geometry F) R,0 ≤ V s) ∧ portfolio F M R T b V p ≤ q

theorem viaRoot (lo : 29 ≤ n) (hi : n ≤ 73)
    (w : WindowPlan 0 i) (hw : w.depth ≤ 11) {q : ℚ}
    (test : Receipt n k (by decide : 0 < 26) w hw 1 (rootM k n) q) :
    occurrenceCost (lengthEvent 0 i) k n ≤ Load.unitCap k * q := by
  obtain ⟨R,p,T,b,Y,np,check,keys,lg,nn,site,pos,bill⟩ := test
  let F := emptyRoster n k (by decide : 0<26) w hw
  obtain ⟨W,prices,le⟩ := reduced F (M:=rootM k n) (fun h e => startEnd k e)
    lg nn site pos bill
  let G := coarse k (by omega : 0<n) (by decide : 0<26) w hw
  have shapeEq (s : Layout) : geom G s = geom F s := by simp only [geom,G,F,coarse,emptyRoster]
  refine le_trans (pairedRoot (k:=k) lo hi w hw R np check T W (coveredBy G keys) ?_)
    (mul_le_mul_of_nonneg_left le (Load.capPos _))
  dsimp only
  intro s hs
  rw [shapeEq]
  exact prices s hs

theorem viaWord (lo : 29 ≤ n) (hi : n ≤ 73) (hj : 4*b.val+c < 26) (hc : c < 4)
    (w : WindowPlan (4*b.val+c) i) (hw : w.depth ≤ 11)
    (V : (Fin n → Paired.Status) → ℕ → ℚ) (nn : ∀ g h,0 ≤ V g h)
    (test : ∀ g r,r ≤ n → Receipt n k hj w hw (b.val+1)
      (partFee k g b.val c r) (V g r))
    (Q : ℕ → Paired.Scalar) (desc : Single.WordCheck (Event.width k) b c V Q) :
    occurrenceCost (lengthEvent (4*b.val+c) i) k n ≤
      Load.unitCap k * Paired.starting (Event.width k) n false (Q 0) := by
  refine Single.finalPrice (by omega) hc (fun _ _ h => h.1.1.1) nn ?_ Q desc
  refine pairedPaid hj w hw hc lo hi V ?_
  intro z s A M g g₀ d inner D a change
  obtain ⟨R,p,T,y,Y,np,check,keys,lg,pos,site,nv,bill⟩ := test g₀ D.card
    (by simpa using card_le_univ D)
  let F := emptyRoster n k hj w hw
  obtain ⟨W,prices,le⟩ := reduced F (M:=partFee k g₀ b.val c D.card)
    (partFeeEnd _ _ _ _ _) lg pos site nv bill
  exact ⟨R,p,T,W,np,check,coveredBy _ keys,prices,le⟩
#print axioms viaWord
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

