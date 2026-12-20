import Uniform2754IncompleteEdges
import Uniform2754IncompleteRowsSound
import Uniform2754ChainRepairGapExactReuse
import Uniform2754ChainRepairGapSiteCap
import Uniform2754ChainRepairGapPairsMass

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
open Finset Batch OrbitLimits OrbitLimits.Suffix OrbitLimits.Suffix.AnyCut
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2754.IncompleteRows (premium)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

variable {k : Fin 3} {i n : ℕ} {x : Ticket}

theorem appendFresh (H : Finset (Term k n i x)) (d b : ℕ) :
    moment H d * SheetMass.freshCount (n-d) b ≤ moment H (d+b) := by
  unfold moment
  rw [sum_mul]
  refine sum_le_sum fun z _ => ?_
  rw [mul_assoc,z.weight_eq]
  exact mul_le_mul_of_nonneg_left (RawGroups.extend z.state.fee z.floor d b) (probNN _)

/-- At a leaf, b names remain fresh. Accepted degrees range from K to n
before any stopped moment is replaced by a stored upper bound. -/
def leaf (M : ℕ → ℚ≥0) (n K d b : ℕ) : ℚ :=
  if K ≤ d+b ∧ d+b ≤ n then M (d+b) else 0

theorem leafNN (M : ℕ → ℚ≥0) (n K d b : ℕ) : 0 ≤ leaf M n K d b := by
  unfold leaf
  split <;> positivity

theorem leafBound (H : Finset (Term k n i x)) (M : ℕ → ℚ≥0)
    (stored : ∀ h ≤ n, moment H h ≤ M h) (K d b : ℕ) (hd : d ≤ n) :
    moment H d * SheetMass.shifted K d (n-d) b ≤ leaf M n K d b := by
  unfold leaf SheetMass.shifted
  by_cases low : K ≤ d+b
  · rw [if_pos low]
    by_cases high : d+b ≤ n
    · rw [if_pos ⟨low,high⟩]
      exact (appendFresh H d b).trans (stored _ high)
    simp [high,SheetMass.freshCount,Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n-d < b)]
  simp [low]

/-- Price the surviving last stops against distinct destinations first.
The sum over possible destinations for each old label can subsequently
be relaxed to an independent upper sum. -/
theorem direct (H : Finset (Term k n i x)) (M : ℕ → ℚ≥0)
    (stored : ∀ h ≤ n, moment H h ≤ M h) (d : ℕ) (hd : d ≤ n)
    (y : ℤ) (l : List Spot) (s : Finset Spot) (B : Spot → ℚ)
    (nn : ∀ u,0 ≤ B u) (cap : ∀ u ∈ l, (∑ z ∈ s,SheetMass.slotRate y u z) ≤ B u) :
    moment H d * SheetMass.expand (SheetMass.shifted s.card d (n-d)) (SheetMass.slotRate y) l s ≤
      SheetMass.reuse B (leaf M n s.card d) l s.card := by
  have eq := SheetMass.gather ({()} : Finset Unit) (fun _ => SheetMass.shifted s.card d (n-d))
    (fun _ => moment H d) l y s
  simp only [sum_singleton] at eq
  rw [eq]
  exact SheetMass.reuseBound nn (leafNN M n s.card d) l s cap
    (fun b _ => leafBound H M stored s.card d b hd)

theorem premiumBound (M : ℕ → ℚ≥0) (p : ℚ≥0) (hp : 0 < p)
    (n K d r b : ℕ) (balance : d+r=K+b) :
    leaf M n K d r ≤ (premium M n K p : ℚ) * (p:ℚ)^b := by
  unfold leaf
  split
  · rename_i h
    have mem : b ∈ range (n+1-K) := mem_range.mpr (by omega)
    have q : M (b+K) / p^b ≤ premium M n K p :=
      le_sup (f:=fun j => M (j+K) / p^j) mem
    rw [show d+r=b+K by omega]
    exact_mod_cast (div_le_iff₀ (pow_pos hp b)).mp q
  positivity

theorem scalar (M : ℕ → ℚ≥0) (p : ℚ≥0) (hp : 0 < p)
    (B : Spot → ℚ) (nn : ∀ u,0 ≤ B u)
    (n K d : ℕ) (l : List Spot) (r b : ℕ) (balance : d+r=K+l.length+b) :
    SheetMass.reuse B (leaf M n K d) l r ≤
      (premium M n K p : ℚ) * (p:ℚ)^b * (l.map fun u => (p:ℚ)+B u).prod := by
  induction l generalizing r b with
  | nil =>
    simp only [SheetMass.reuse,List.map_nil,List.prod_nil,mul_one]
    exact premiumBound M p hp n K d r b (by simpa using balance)
  | cons u l ih =>
    rw [List.length_cons] at balance
    rw [SheetMass.reuse,List.map_cons,List.prod_cons]
    have prodNN : 0 ≤ (l.map fun u => (p:ℚ)+B u).prod := by
      apply List.prod_nonneg
      intro z hz
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hz
      exact add_nonneg (by positivity) (nn v)
    have t := ih r (b+1) (by omega)
    rw [pow_succ] at t
    refine le_trans (add_le_add t (show _ ≤ B u * ((premium M n K p : ℚ) *
      (p:ℚ)^b * (l.map fun u => (p:ℚ)+B u).prod) from ?_)) (le_of_eq (by ring))
    split
    · rw [zero_mul]
      exact mul_nonneg (nn _) (by positivity)
    exact mul_le_mul_of_nonneg_left (ih (r-1) b (by omega)) (nn _)

/-- A threshold for each last stop prices the most expensive secondary
sites. The resulting scalar is multiplied by the actual invoice premium. -/
theorem secondary (H : Finset (Term k n i x)) (M : ℕ → ℚ≥0)
    (stored : ∀ h ≤ n, moment H h ≤ M h) (p : ℚ≥0) (hp : 0 < p)
    (a : Grouped.Shape) (l : List Spot) (hd : l.length ≤ n)
    (s : Finset Spot) (sub : s ⊆ slotsHere a.g a.h)
    (b : ℕ → Spot → ℚ) (nn : ∀ h u,0 ≤ b h u) :
    moment H l.length * SheetMass.expand (SheetMass.shifted s.card l.length (n-l.length))
      (SheetMass.slotRate a.y) l s ≤
      (premium M n s.card p : ℚ) *
        (l.map fun u => (p:ℚ) + Grouped.ceiling a b s.card u).prod := by
  have nonneg := Grouped.ceilingNN a nn s.card
  refine (direct H M stored _ hd a.y l s _ nonneg
    (fun u _ => Grouped.topSites b sub u)).trans ?_
  simpa using scalar M p hp _ nonneg n s.card l.length l s.card 0 (by omega)

#print axioms secondary
/-- Physical plans sharing a last-stop list can be summed before pricing
fresh labels. The prior inequality may include the single exceptional
factor and any already paid primary returns. -/
theorem groupSecondary {I : Type} (S : Finset I) (L : I → Instance n i)
    (H : Finset (Term k n i x)) (M : ℕ → ℚ≥0)
    (stored : ∀ h ≤ n, moment H h ≤ M h) (p : ℚ≥0) (hp : 0 < p)
    (a : Grouped.Shape) (same : Grouped.agrees S L a)
    (l : List Spot) (hd : l.length ≤ n)
    (last : ∀ t∈S, GapEdges.survivors ((L t).listed.map SheetMass.bare)
      (GapEdges.seen (L t).listed) = l)
    (s : Finset Spot) (sub : s ⊆ slotsHere a.g a.h)
    (b : ℕ → Spot → ℚ) (nn : ∀ h u,0 ≤ b h u)
    (C : ℚ) (pos : 0 ≤ C)
    (paid : ∑ t∈S,(L t).mult*(L t).d.prior ≤ C * moment H l.length) :
    (∑ t∈S,(L t).mult*(L t).d.mass s) ≤
      C * ((premium M n s.card p : ℚ) *
        (l.map fun u => (p:ℚ) + Grouped.ceiling a b s.card u).prod) := by
  let F := SheetMass.shifted s.card l.length (n-l.length)
  let E := SheetMass.expand F (SheetMass.slotRate a.y) l s
  have nonneg : 0 ≤ E :=
    (SheetMass.shiftedNN _ _ _ _).trans (SheetMass.extra (f:=F) (SheetMass.shiftedNN _ _ _)
      (fun _ _ => followNN ..) l s)
  refine le_trans (b:=(∑ t∈S,(L t).mult*(L t).d.prior)*E) ?_
    ((mul_le_mul_of_nonneg_right paid nonneg).trans ?_)
  · rw [sum_mul]
    refine sum_le_sum fun t ht => ?_
    obtain ⟨g,h,y,_⟩ := same t ht
    have u := (L t).d.pairedMass (s:=s) (by rw [g,h];exact sub)
    have degree : (code (L t).listed).degree = l.length :=
      (GapEdges.plan (L t).d).lastLength.symm.trans (congrArg List.length (last t ht))
    rw [RawGroups.unspent,degree,last t ht,y] at u
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left u (L t).nn
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (secondary H M stored p hp a l hd s sub b nn) pos

#print axioms groupSecondary
#print axioms direct
#print axioms scalar
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Stopped
