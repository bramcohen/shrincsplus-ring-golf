import LaneKey
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local instance] records population
open _root_.Short2755.Primary.Trio.Joint (offset)
attribute [local irreducible] edge paths
variable (i : Fin 31) (x : Phys) (a b : Item i x) (t : ℕ)
def commonBefore := pathStart x i a = pathStart x i b ∧
  ∀ u<t, blockKey i x u a = blockKey i x u b

variable (h : commonBefore i x a b t)
include h
theorem priorPulse (j : Fin (load i)) (n : ℕ) (hn : n<43) (lt : n<offset t) :
    pulse (edge (paths i x a j) n) (edge (liftPath x) n) =
    pulse (edge (paths i x b j) n) (edge (liftPath x) n) := by
  have p : stage n<t := by
    by_contra! r
    have q : offset t ≤ offset (stage n) := sum_le_sum_of_subset (range_mono r)
    exact not_le.mpr lt (q.trans (containsStage n (by omega)).2.1)
  have e := congrArg (fun s : Script => s.word ⟨n,hn⟩) (congrFun (h.2 _ p) j)
  simpa only [blockKey,cutScript,script,if_true] using e

theorem commonUsed (u : ℕ) (p : u<t) (ht : t<14) :
    U x (paths i x a) u=U x (paths i x b) u := by
  apply filter_congr
  intro j _
  have m (n : ℕ) (q : rangeAt u n) :
      touch (edge (paths i x a j) n) (edge (liftPath x) n) ↔
      touch (edge (paths i x b j) n) (edge (liftPath x) n) := by
    have z : offset (u+1) ≤ offset t := sum_le_sum_of_subset (range_mono p)
    have e := priorPulse _ _ _ _ _ h j _ q.2.2 (q.2.1.trans_le z)
    rw [←not_iff_not,←silent,←silent,e]
  simp only [used,show u≠13 by omega,false_and,or_false,markedIn]
  exact exists_congr fun n => and_congr_right (m n)

theorem commonK (u : ℕ) (p : u≤t) (ht : t<14) :
    K x (paths i x a) u=K x (paths i x b) u := by
  apply filter_congr
  intro j _
  rw [active,active,if_pos (show u<14 by omega),if_pos (show u<14 by omega)]
  unfold sameParent
  cases u with
  | zero =>
    rw [show offset 0=0 from rfl,sameZero,sameZero,←sameFlag,←sameFlag]
    change ((script x (paths i x a j)).startSame=true) ↔ ((script x (paths i x b j)).startSame=true)
    rw [readStart,readStart,h.1]
  | succ u =>
    have o := (startIn u (by omega)).2.1
    have e := (startIn (u+1) (by omega)).2.2
    let n := offset (u+1)-1
    have k : n+1=offset (u+1) := by unfold n;omega
    have m : offset (u+1) ≤ offset t := sum_le_sum_of_subset (range_mono p)
    have r := priorPulse _ _ _ _ _ h j n (by omega) (by omega)
    have f (v w : Path)
        (eq : pulse (edge v n) (edge (liftPath x) n)=pulse (edge w n) (edge (liftPath x) n))
        (a : (edge v (offset (u+1))).1 = (edge (liftPath x) (offset (u+1))).1) :
        (edge w (offset (u+1))).1 = (edge (liftPath x) (offset (u+1))).1 := by
      rw [←k,equalParent _ _ _ (by omega)] at a ⊢
      rw [←recoverPulse _ _ _ eq (.inr (.inl a))]
      exact a
    exact ⟨f _ _ r,f _ _ r.symm⟩

theorem commonX (u : ℕ) (p : u≤t) (ht : t<14) :
    X x (paths i x a) u=X x (paths i x b) u := by
  cases u with
  | zero => simp [X]
  | succ u => rw [X,X,commonUsed _ _ _ _ _ h u p ht,commonK _ _ _ _ _ h _ p ht]

theorem commonY (u : ℕ) (p : u≤t) (ht : t<14) :
    Y x (paths i x a) u=Y x (paths i x b) u := by
  cases u with
  | zero => simp [Y]
  | succ u => rw [Y,Y,commonX _ _ _ _ _ h u (by omega) ht]

theorem commonZ (u : ℕ) (p : u≤t) (ht : t<14) :
    Z x (paths i x a) u=Z x (paths i x b) u := by
  cases u with
  | zero => simp [Z]
  | succ u => rw [Z,Z,commonY _ _ _ _ _ h u (by omega) ht]

theorem commonV (u : ℕ) (p : u≤t) (ht : t<14) :
    V x (paths i x a) u=V x (paths i x b) u := by
  cases u with
  | zero => simp [V]
  | succ u => rw [V,V,commonZ _ _ _ _ _ h u (by omega) ht,commonUsed _ _ _ _ _ h u p ht]
#print axioms commonK
#print axioms commonV
end
end Short2755.Primary.Trio.Track.Block
