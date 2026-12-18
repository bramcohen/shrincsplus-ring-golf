import TrioTarget
import Owners
namespace Short2755.Primary.Trio
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
open ShrincsGolfCandidate.CodeW.Mean
def draw (p : Phys) := tag (liftPath p) 0
def seam (p : Phys) := (2*pos 16 (draw p) 13 1)%2049
abbrev Rest := Fin 16 × (Fin 11 → Fin 8)
def tail (p : Phys) : Rest := (⟨(draw p).leaf 1,leaf_lt _ 1⟩,
  fun j => ⟨(draw p).leaf (j.val+3),by
    simpa [roundL,show ¬ j.val+3 < 2 by omega,show j.val+3 < 14 by omega] using leaf_lt (draw p) (j.val+3)⟩)
theorem digitAt (p : Phys) (s : Fin 14) : (draw p).leaf s.val = (p.2 s).val := by
  have e : (draw p).lf s.castSucc = p.2 s := by
    simp only [draw,tag,Terminal.attach,Fin.snoc_castSucc]
    rfl
  rw [Choice.leaf,dif_pos (show s.val < 15 by omega)]
  exact congrArg Fin.val e
theorem seamInject (p q : Phys) (eq : seam p = seam q) (e : tail p = tail q) : p=q := by
  have h1 : (draw p).leaf 1 = (draw q).leaf 1 := congrArg Fin.val (Prod.mk.inj e).1
  have mid (j : ℕ) (hj : 3 ≤ j) (hl : j ≤ 13) : (draw p).leaf j = (draw q).leaf j := by
    have v := congrArg Fin.val (congrFun (Prod.mk.inj e).2 ⟨j-3,by omega⟩)
    simp only [Nat.sub_add_cancel hj] at v
    exact v
  have pre : pos 16 (draw p) 13 1 = pos 16 (draw q) 13 1 := by
    have hp := Rare.smallPos (.inl rfl : 16=16 ∨ 16=32) (draw p) 13 1
    have hq := Rare.smallPos (.inl rfl : 16=16 ∨ 16=32) (draw q) 13 1
    unfold seam at eq
    have hd := congrArg (fun x : ℕ => (1025*x)%2049) eq
    simp only [Nat.mul_mod_mod] at hd
    omega
  have slots (r : ℕ) (a : 2 ≤ r) (b : r ≤ 13) :
      (draw p).leaf (code 16 r) = (draw q).leaf (code 16 r) := by
    by_cases h : r=2
    · subst r; exact h1
    rw [show code 16 r = r by unfold code; split <;> simp_all]
    exact mid r (by omega) b
  have base := Rare.undo (Or.inl rfl) (draw p) (draw q) 13 1 (by omega)
    (fun k _ => by unfold Whole2049.bit; rw [slots 13 (by decide) (by decide)]) pre
  have rewind (r : ℕ) (a : 2 ≤ r) (b : r ≤ 13)
      (hc : ownerAt 16 (draw p) r = ownerAt 16 (draw q) r) :
      ownerAt 16 (draw p) 2 = ownerAt 16 (draw q) 2 := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases g : r+1=2
      · rwa [g] at hc
      apply ih (by omega) (by omega)
      apply Rare.undo (Or.inl rfl) _ _ r (width 16 r) (by omega) _ hc
      intro j _
      unfold Whole2049.bit
      rw [slots r (by omega) (by omega)]
  have top := rewind 13 (by decide) (by decide) base
  rw [Rare.initial (Or.inl rfl), Rare.initial (Or.inl rfl)] at top
  have u (v : Phys) : (draw v).u.val = v.1.val := by
    change v.1.val + 16*0 = v.1.val
    omega
  have hp : (draw p).leaf 0 < 16 := leaf_lt _ 0
  have hq : (draw q).leaf 0 < 16 := leaf_lt _ 0
  have ap : (draw p).leaf 2 < 8 := leaf_lt _ 2
  have aq : (draw q).leaf 2 < 8 := leaf_lt _ 2
  simp only [Rare.top,if_true,u] at top
  apply Prod.ext (Fin.ext (by omega))
  funext s
  apply Fin.ext
  rw [←digitAt,←digitAt]
  by_cases h : 3 ≤ s.val
  · exact mid s.val h (by omega)
  rcases (show s.val=0 ∨ s.val=1 ∨ s.val=2 by omega) with g|g|g <;> rw [g] <;> omega

theorem atom (j : ℕ) : umean Phys (fun p => if seam p=j then (1:ℚ) else 0) ≤ 1/2048 := by
  have h := Rare.smallFiber seam tail j seamInject
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at h
  unfold umean
  rw [card]
  simp only [sum_boole,Nat.cast_pow,Nat.cast_ofNat]
  have v : ((univ.filter (fun p => seam p = j)).card : ℚ) ≤ (16:ℚ)*8^11 := by exact_mod_cast h
  apply (div_le_div_of_nonneg_right v (show (0:ℚ) ≤ 2^48 by norm_num)).trans
  norm_num
#print axioms atom
end
end Short2755.Primary.Trio
