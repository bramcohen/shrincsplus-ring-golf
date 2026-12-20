import Uniform2754IncompleteGuardTile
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
namespace GuardTile
open Paths
abbrev Digit := PhysicalRanks.Rank
def digit (r : Rank) := PhysicalRanks.rankEquiv.symm (splitRanks r).2

def whole : Rank ≃ Vector11 × Digit :=
  splitRanks.trans (Equiv.prodCongr (Equiv.refl _) PhysicalRanks.rankEquiv.symm)

def rows (H : Type) : (H → Rank) ≃ (H → Vector11) × (H → Digit) where
  toFun x := (fun i => (whole (x i)).1,fun i => (whole (x i)).2)
  invFun x i := whole.symm (x.1 i,x.2 i)
  left_inv x := by funext i; simp
  right_inv x := by simp

theorem meanLast (F : Digit → ℚ) :
    avg (fun r => F (digit r)) = avg F := by
  change avg (fun r => F (whole r).2) = _
  rw [avgCongr whole,avgProd]
  simp only [Equiv.apply_symm_apply]
  let _ : Nonempty Vector11 := ⟨(whole 0).1⟩
  exact avgConst _

theorem meanRows {H : Type} [Fintype H] [DecidableEq H] (F : (H → Digit) → ℚ) :
    avg (fun x : H → Rank => F (fun i => digit (x i))) = avg F := by
  change avg (fun x => F ((rows H) x).2) = _
  rw [avgCongr (rows H),avgProd]
  simp only [Equiv.apply_symm_apply]
  let _ : Nonempty Vector11 := ⟨(whole 0).1⟩
  exact avgConst _

theorem restrictRows (s : Finset (Fin n)) (F : (s → Rank) → ℚ) :
    avg (fun x : Fin n → Rank => F (fun i => x i.val)) = avg F := by
  let E := Equiv.piEquivPiSubtypeProd (fun j => j ∈ s) (fun _ => Rank)
  change avg (fun x => F (E x).1) = _
  rw [avgCongr E,avgProd]
  simp only [Equiv.apply_symm_apply,avgConst]

def endOf (y : Tile) (r : Digit) : End :=
  PhysicalRanks.realize y.1 (y.2.1,y.2.2,r)

def guardMass {H : Type} [Fintype H] [DecidableEq H] (a : Tile) (v : H → Tile) :=
  avg (fun r : Digit => avg (fun x : H → Digit =>
    Masks.ind (Guard (fun i => endOf (v i) (x i)) (endOf a r))))

def start (bs : List Bool) : Tile :=
  (siteAt 0,direction (origin bs) 0,direction (origin bs) 1)

theorem restrictJoint (s : Finset (Fin n)) (F : Digit → (s → Digit) → ℚ) :
    avg (fun d : DrawRanks n => F (digit d.1) (fun i => digit (d.2 i.val))) =
      avg (fun r => avg (F r)) := by
  rw [avgProd,←meanLast (fun r => avg (F r))]
  apply congrArg avg
  funext r
  rw [←meanRows (F (digit r)),←restrictRows s (fun x => F (digit r) (fun i => digit (x i)))]

theorem rankBound (k : Fin 3) (s : Finset (Fin n)) (e : Shape n)
    (b : s → Bool) :
    probability (fun d => earliest k 44 s d e) ≤
      guardMass (start e.1) (fun i : s => tile (e.2 i.val) (b i)) := by
  unfold guardMass
  refine le_trans ?_ (le_of_eq (restrictJoint s (fun r x =>
    Masks.ind (Guard (fun i : s => endOf (tile (e.2 i.val) (b i)) (x i)) (endOf (start e.1) r)))))
  refine probMono (Q:=fun d : DrawRanks n => Guard
    (fun i : s => endOf (tile (e.2 i.val) (b i)) (digit (d.2 i.val))) (endOf (start e.1) (digit d.1))) ?_
  intro d h
  have ok := fromShape (by decide) h
  obtain ⟨_,_,_,_,_,a,_⟩ := h
  exact guard ok (fun i hi => (a i hi).2.1.1) b

#print axioms rankBound
end GuardTile
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
