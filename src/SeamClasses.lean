import SeamPricing
namespace Short2755.Primary.Trio.Track.Price
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 2000
attribute [local irreducible] edge Joint.read wire lowPos lastBit


def classKey (x : Phys) : ℕ × Fin 2 × Fin 2 :=
  (parent (liftPath x),first (liftPath x),second (liftPath x))

theorem wireLift (x : Phys) : wire (liftPath x)=encode x := by
  rw [wire]
  apply congrArg encode
  refine Prod.ext ?_ rfl
  apply Fin.ext
  change (x.1.val+16*0)%16=x.1.val
  omega

def partKey (n : ℕ) := (n/16392,n%2)
theorem residueKey (m n : ℕ) (s : partKey m=partKey n) (p : m/4%2049=n/4%2049)
    (a : m/4%2=n/4%2) (b : m/2%2=n/2%2) : m=n := by
  unfold partKey at s
  obtain ⟨s,t⟩ := Prod.mk.inj s
  have half : m/4/2049/2 = n/4/2049/2 := by simpa only [Nat.div_div_eq_div_mul] using s
  have odd (x : ℕ) : x%2 = (x/2049 + x%2049)%2 := by
    conv_lhs => rw [← Nat.div_add_mod x 2049]
    generalize x/2049 = q
    generalize x%2049 = r
    omega
  have key (q r q' : ℕ) (h : q/2 = q'/2) (e : (q+r)%2 = (q'+r)%2) : q = q' := by omega
  have same : m/4 = n/4 := by
    rw [← Nat.div_add_mod (m/4) 2049, ← Nat.div_add_mod (n/4) 2049, p]
    congr 2
    apply key _ (n/4%2049) _ half
    calc (m/4/2049 + n/4%2049)%2 = (m/4/2049 + m/4%2049)%2 := by rw [p]
      _ = m/4%2 := (odd _).symm
      _ = n/4%2 := a
      _ = (n/4/2049 + n/4%2049)%2 := odd _
  clear s p a half odd key
  omega

theorem keyUnique (x y : Phys) (e : classKey x=classKey y)
    (s : partKey (encode x).val=partKey (encode y).val) : x=y := by
  apply encodeInj
  apply Fin.ext
  obtain ⟨p,t⟩ := Prod.mk.inj e
  obtain ⟨a,b⟩ := Prod.mk.inj t
  have f := congrArg Fin.val a
  have g := congrArg Fin.val b
  simp only [parent,first,second,edge,Joint.read,wireLift] at p f g
  exact residueKey _ _ s p f g

theorem inRange (m n : ℕ) (h : m<n) :
    partKey m ∈ range ((n+16391)/16392) ×ˢ range 2 := by
  rw [mem_product,mem_range,mem_range]
  change m/16392 < (n+16391)/16392 ∧ m%2 < 2
  omega

theorem classCount (k : ℕ × Fin 2 × Fin 2) (n : ℕ) (hn : ∀ x : Phys, (encode x).val < n) :
    (univ.filter fun x => classKey x=k).card ≤ ((n+16391)/16392)*2 := by
  let A := univ.filter fun x => classKey x=k
  let U := range ((n+16391)/16392) ×ˢ range 2
  have bound : A.card ≤ U.card := by
    apply card_le_card_of_injOn (fun x => partKey (encode x).val)
    · intro x _
      have z : (encode x).val < n := hn x
      exact inRange _ n z
    · intro x hx y hy d
      exact keyUnique x y ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) d
  simpa only [U,card_product,card_range] using bound

theorem capClass (k : ℕ × Fin 2 × Fin 2) :
    umean Phys (fun x => if classKey x=k then (1:ℚ) else 0) ≤ 1/8192 := by
  have bound := classCount k (2^48) (fun x => (encode x).isLt)
  rw [umean,Trio.card]
  simp only [sum_boole,Nat.cast_pow,Nat.cast_ofNat]
  apply le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr bound) (by norm_num))
  norm_num

#print axioms capClass
end
end Short2755.Primary.Trio.Track.Price
