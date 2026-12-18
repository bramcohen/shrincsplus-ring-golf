import WrapRates
import JointWrap
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
attribute [local irreducible] edge Joint.read wire lowPos lastBit

theorem activeBit {i : Fin 31} (hi : layer i = 0) (x : Phys) (v : Path) :
    home i (pack v 0)=dest i x ↔ alignedBit x (lastBit (liftPath x)) v := by
  rw [Fin.ext_iff]
  change (home i (pack v 0)).val = (home i (pack (liftPath x) 0)).val ↔ _
  rw [homeVal hi,homeVal hi,(endRead v).1,(endRead (liftPath x)).1]
  have a := lastSmall v
  have b := lastSmall (liftPath x)
  unfold alignedBit wanted
  omega

def physicalRate (x : Phys) (e : Path → Prop) : Rate :=
  (umean Path (fun v => if e v ∧ ¬alignedBit x (lastBit (liftPath x)) v then 1 else 0),
   umean Path (fun v => if e v ∧ alignedBit x (lastBit (liftPath x)) v then 1 else 0))

theorem feasible (x : Phys) (e : Path → Prop) (p : Pattern) (h : ∀ v, e v → realizes v p) :
    (physicalRate x e).1 + (physicalRate x e).2 ≤ mass p ∧
    0 ≤ (physicalRate x e).1 ∧ 0 ≤ (physicalRate x e).2 := by
  unfold physicalRate
  simp only
  refine ⟨?_,umean_nonneg (fun v => by split <;> norm_num),umean_nonneg (fun v => by split <;> norm_num)⟩
  rw [←umean_add]
  apply le_trans _ (Joint.one p)
  apply umean_mono
  intro v
  by_cases a : e v
  · rw [Joint.hit,if_pos (toWire (h v a))]
    simp only [a,true_and]
    split <;> simp_all
  · simp only [a,false_and,if_false,zero_add,Joint.hit]
    split <;> norm_num

theorem massNN (p : Pattern) : 0 ≤ mass p :=
  nonneg_of_mul_nonneg_right ((Nat.cast_nonneg _).trans (countBound p)) (by norm_num)

theorem oldHit (x : Phys) (e : Path → Prop) (p : Pattern) (h : ∀ v, e v → realizes v p)
    (j : ℕ) (hj : j<44) (rest : p.rest=2*2^j) :
    (physicalRate x e).2 ≤ mass p * (1/2) ∧
    (8≤j → (physicalRate x e).2 ≤ mass p * (1/256)) := by
  let y := wanted x+2304
  let b := lastBit (liftPath x)
  have prior : (physicalRate x e).2 ≤
      umean Path (fun v => if realizes v p ∧ Joint.terminal v y b then 1 else 0) := by
    apply umean_mono
    intro v
    split
    · rename_i a
      exact le_of_eq (if_pos ⟨h v a.1,shiftedClass _ _ _ a.2⟩).symm
    · split <;> norm_num
  by_cases m : p.marks=[] → p.same=true
  · have f := prior.trans (grouped p _ y b rest m)
    rw [Nat.cast_pow,Nat.cast_ofNat] at f
    have z := suffixCost (finish p.start p.marks*2^j) y j hj
    exact ⟨f.trans (mul_le_mul_of_nonneg_left z.1 (massNN p)),
      fun hj' => f.trans (mul_le_mul_of_nonneg_left (z.2 hj') (massNN p))⟩
  · push Not at m
    have hmass : mass p = 15/16 := by rw [Joint.mass,if_neg m.2,m.1]
    have prior' : (physicalRate x e).2 ≤ umean Path (ind (unmarked y b)) := by
      apply umean_mono
      intro v
      split
      · rename_i a
        have u : wire v ∈ (unmarked y b).paths := mem_filter.mpr
          ⟨mem_univ _,readTerminal _ _ _ (shiftedClass _ _ _ a.2)⟩
        rw [ind,if_pos u]
      · exact indNN _ _
    have z := prior'.trans (Joint.single (unmarked y b))
    change _ ≤ 15/16 * ((area 0 (16*2^43) y).card / (30*2^43:ℚ)) at z
    have q := z.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (fullLong _ _ _)) (by norm_num)) (by norm_num))
    rw [hmass]
    exact ⟨q.trans (by decide +kernel),fun _ => q.trans (by decide +kernel)⟩
#print axioms oldHit
#print axioms activeBit
#print axioms feasible
end
end Short2755.Primary.Trio.Track
