import SeamPricing
namespace Short2755.Primary.Trio.Track.Price
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit
attribute [local irreducible] headPattern bucket physicalRate parent

theorem endFee (x : Phys) (h : Trio.exceptional x) (w : Path)
    (r : (headPattern x w).rest = 2*2) :
    (physicalRate x (bucket x w)).2 ≤ mass (headPattern x w)*fee x w := by
  obtain ⟨j,lo,_,rest,last⟩ := duration x w
  have e : j=1 := by
    by_contra e
    have u : 4 ≤ (2:ℕ)^j :=
      pow_le_pow_right₀ (by decide : 1 ≤ (2:ℕ)) (show 2 ≤ j by omega)
    omega
  subst j
  obtain ⟨m,c⟩ := last (by decide)
  have i : bucket x w w := by rw [bucket];exact ⟨rfl,rfl⟩
  let p := headPattern x w
  have f : parent w=finish p.start p.marks := by
    rw [parent,edge]
    exact finalResidue w p (realizesHead x w w i) 1 (by decide) (fun s => (m s).elim) r
  have prior : (physicalRate x (bucket x w)).2 ≤ umean Path (fun v =>
      if realizes v p ∧ Joint.terminal v (wanted x+2304) (lastBit (liftPath x)) then 1 else 0) := by
    rw [physicalRate]
    apply umean_mono
    intro v
    split
    · rename_i a
      exact le_of_eq (if_pos ⟨realizesHead x w v a.1,shiftedClass _ _ _ a.2⟩).symm
    · split <;> norm_num
  apply (prior.trans (grouped p 2 _ _ r (fun s => (m s).elim))).trans
  apply mul_le_mul_of_nonneg_left _ (massNN p)
  rw [←f,show 2*((2:ℕ):ℚ)=4 by norm_num]
  exact shortProjection w x h (c w i).1

def fineRate (x : Phys) (hx : border x) (w : Path) : ℚ :=
  if timeLeft x hx w = 1 then fee x w else occupancyRate (timeLeft x hx w)

theorem fineJoint {J : Type} [DecidableEq J] (s : Finset J) (x : Phys) (hx : border x)
    (h : Trio.exceptional x) (v : J → Path) (g : ℕ → ℚ) (nn : ∀ n, 0 ≤ g n) (inc : Monotone g) :
    totalCost s (fun i => physicalRate x (bucket x (v i))) g ≤
      (∏ i ∈ s, mass (headPattern x (v i))) *
        totalCost s (fun i => bern (fineRate x hx (v i))) g := by
  apply jointDomination s _ _ _ _ _ _ _ _ nn inc
  · exact fun i _ => (feasible x _ _ (realizesHead x (v i))).1
  · intro i _
    rw [fineRate]
    split
    · rename_i t
      have r : (headPattern x (v i)).rest = 2*2^(timeLeft x hx (v i)) :=
        (byAge x hx (v i)).choose_spec.2.2.1
      rw [t] at r
      exact endFee x h (v i) r
    · exact (byAge x hx (v i)).choose_spec.2.2.2
  · exact fun i _ => (feasible x _ _ (realizesHead x (v i))).2
  · intro i _
    unfold fineRate fee limit occupancyRate
    split_ifs <;> norm_num

theorem finePolynomial (x : Phys) (i : Fin 31) (hi : layer i = 0)
    (se : Trio.exceptional x)
    (v : Fin (load i) → Path) (g : ℕ → ℚ) (nn : ∀ n, 0 ≤ g n) (inc : Monotone g) :
    umean (Fin (load i) → Path) (fun B => if inside x v B then g (occupancy i B (dest i x)) else 0) ≤
      (∏ j, mass (headPattern x (v j))) *
        ∑ r ∈ range (load i+1), poly ((univ : Finset (Fin (load i))).toList.map
          (fun j => bern (fineRate x (atSeam x se) (v j)))) r * g r := by
  simp_rw [realCount x i hi]
  rw [priced]
  apply (fineJoint _ x (atSeam x se) se v g nn inc).trans
  apply le_of_eq
  congr 1
  have t := groupCost (fun j => bern (fineRate x (atSeam x se) (v j)))
    (univ : Finset (Fin (load i))).toList (nodup_toList _) g
  simpa only [toList_toFinset,length_toList,card_univ,Fintype.card_fin,totalCost] using t

#print axioms finePolynomial
end
end Short2755.Primary.Trio.Track.Price
