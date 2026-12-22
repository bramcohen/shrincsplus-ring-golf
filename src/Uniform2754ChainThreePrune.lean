import Uniform2754ChainThreeTrim
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}


namespace Project


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins.Account Coins.Account.CarrierEncode Paired


open Coins CarrierEvent CarrierEncode.OwnerCode



variable {d a : ℕ}


open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix





namespace Opening
open Reentry.Uniform2754.HighSource

theorem zeroDebit (d : ℕ) (c : Coins.Account) (l : Lane) :
    Idle.debit 0 (resize d ∅ c) d l (exactRate d ∅) = 0 := by
  by_cases m : l = .none
  · simp [Idle.debit,m]
  cases e : c.hot <;>
    simp [Idle.debit,resize,e,rateEmpty,Density.debit,m,Account.reserve,
      Account.price,Account.fee,Credit.fee]

theorem zeroRow (P : Pool n) (d : ℕ) (L : ℕ → Rolling.Step) (t : Directions)
    (i : Fin n) (e : P.seeds t i = ∅) :
    rowValue (P.tighten d) d L t = 0 := by
  rw [rowValue,foldEq]
  apply sum_eq_zero
  intro a _
  rw [prod_eq_zero (mem_univ i),zero_mul]
  simp only [Pool.tighten,e,card_empty]
  exact zeroDebit ..

abbrev HeadBits (j : Fin 44) := Fin (alignedStart j) → Bool

def extend (r : HeadBits j) := append r (fun _ => false)

def present (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (k : Fin 3)
    (p : Atom n) (r : HeadBits j) (z : Profile n j) :=
  ∀ i, (((z.pool s hj g k p).trim (alignedStart j)).seeds (extend r) i).Nonempty

theorem absent {z : Profile n j} {hj : j.val ≤ 27} {g : Fin 3 ↪ Fin n} {p : Atom n}
    {r : HeadBits j} (W : Price) (h : ¬present s hj g k p r z) :
    costAt z s hj g k p W r = 0 := by
  obtain ⟨i,e⟩ := not_forall.mp h
  exact zeroRow _ _ _ _ i (not_nonempty_iff_eq_empty.mp e)

#print axioms zeroDebit
#print axioms absent


def reading (j : Fin 44) (k : Fin 3) (u : Fin 64) (t : Directions)
    (x : Fin (n+1) → Seed) : Profile n j :=
  ⟨u,fun i => hits (alignedStart j) t (x i),
    fun i => recordView k u t (x i) (alignedStart j)⟩

def possible (n : ℕ) (j : Fin 44) (k : Fin 3) (r : HeadBits j) :=
  univ.biUnion fun u : Fin 64 =>
    univ.image fun x : Fin (n+1) → Seed => reading j k u (extend r) x

def reachableRows (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (k : Fin 3)
    (p : Atom n) (r : HeadBits j) :=
  (possible n j k r).filter fun z =>
    present s hj g k p r z ∧ z.lit = (z.pool s hj g k p).hot ∧ (z.pool s hj g k p).codes.Nonempty

def profiles (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (k : Fin 3)
    (p : Atom n) :=
  univ.biUnion fun r : HeadBits j => reachableRows s hj g k p r

def observe (j : Fin 44) (t : Directions) : HeadBits j := fun i => bitAt t i.val

theorem restored (hj : j.val ≤ 27) (t : Directions) :
    samePrefix (alignedStart j) (extend (observe j t)) t := by
  intro i hi
  exact first ((safeCut hj).trans (by decide)) (observe j t) _ ⟨i,hi⟩


theorem physicalReading (hj : j.val ≤ 27) (k : Fin 3) (r : Ticket) (b : Bucket (n+1)) :
    profile j k b r ∈ possible n j k (observe j (turnTape r)) := by
  have h := restored hj (turnTape r)
  apply mem_biUnion.mpr
  refine ⟨r.1.1,mem_univ _,mem_image.mpr ⟨physicalSeeds k b r,mem_univ _,?_⟩⟩
  have e (x : Seed) : hits (alignedStart j) (extend (observe j (turnTape r))) x =
      Account.live (play x) (goal 0 (turnTape r)) (alignedStart j) := by
    rw [←hitsEq]
    simp only [hits,h.goalEq]
  simp only [reading,e,h.recordEq,physicalView (safeCut hj)]
  rfl

theorem catalogSub (hj : j.val ≤ 27) (s : Fin 3) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) :
    catalog j s hj g k p ⊆ profiles s hj g k p := by
  intro z hz
  obtain ⟨⟨b,r⟩,m,rfl⟩ := mem_image.mp hz
  have h : Holds j s hj g k r b p := (mem_filter.mp m).2.2.2
  let Z := profile j k b r
  let P := Z.pool s hj g k p
  have x : P.contains k (alignedStart j) b r := h.inRow
  have y := (P.trimContains k (alignedStart j) b r).mpr x
  refine mem_biUnion.mpr ⟨observe j (turnTape r),mem_univ _,mem_filter.mpr
    ⟨physicalReading hj k r b,?_,x.2.1.symm,⟨_,x.1 (drawOf (b,r))⟩⟩⟩
  intro i
  have a := restored hj (turnTape r)
  have same := (trimEq a (a.profileEq Z hj s g k p)).1
  rw [same]
  exact ⟨_,y.2.2 i⟩

#print axioms catalogSub


theorem rowsIff (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) (r : HeadBits j) (z : Profile n j) :
    z ∈ reachableRows s hj g k p r ↔ present s hj g k p r z ∧
      z.lit = (z.pool s hj g k p).hot ∧ (z.pool s hj g k p).codes.Nonempty := by
  rw [reachableRows,mem_filter]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  choose x m using h.1
  refine mem_biUnion.mpr ⟨z.owner,mem_univ _,mem_image.mpr ⟨x,mem_univ _,?_⟩⟩
  have l : (fun i => hits (alignedStart j) (extend r) (x i)) = z.lit := by
    rw [h.2.1]
    exact funext fun i => (mem_filter.mp (m i)).2
  have e : (fun i => recordView k z.owner (extend r) (x i) (alignedStart j)) = z.traces := by
    let _ : DecidableEq (Trace (alignedStart j)) := fun _ _ => Classical.propDecidable _
    exact funext fun i => (mem_filter.mp (mem_filter.mp (m i)).1).2
  unfold reading
  rw [l,e]

#print axioms rowsIff

theorem prune (s : Fin 3) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (p : Atom n) (r : HeadBits j) (W : Price) (F : Profile n j → ℚ) :
    ∑ z ∈ profiles s hj g k p, costAt z s hj g k p W r * F z =
      ∑ z ∈ reachableRows s hj g k p r, costAt z s hj g k p W r * F z := by
  symm
  apply sum_subset (fun z hz => mem_biUnion.mpr ⟨r,mem_univ _,hz⟩)
  intro z hz no
  obtain ⟨a,_,e⟩ := mem_biUnion.mp hz
  have y := ((rowsIff ..).mp e).2
  have miss : ¬ present s hj g k p r z := fun h => no ((rowsIff ..).mpr ⟨h,y⟩)
  rw [absent W miss,zero_mul]

#print axioms prune
end Opening
end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
