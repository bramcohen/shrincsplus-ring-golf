import Uniform2754ChainOrderedProofRoles
import Uniform2754ChainOrderedProofTagged
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Paired
variable {I : Type} [Fintype I] [DecidableEq I] {p : Fin 44} {g : ℕ} {H : Ticket → Prop}

def ticketRoles (k : Fin 3) (x : Ticket) (p : Fin 44) (g : ℕ) (i : I) : Option I → Ticket → Path
  | none => carry k x p g
  | some j => if j=i then mask k x p g else Event.path k

theorem splitAsRoles (i : I) (z : (I → Ticket) × Ticket) :
    splitPair (Event.path k ∘ z.1) i (afterPair k x p g (z.1 i,z.2)) =
      fun j => ticketRoles k x p g i j
        (padFun i (twins (p.val+1+g) ((firstFrame k x p.val).turnBit false)) z j) := by
  funext j
  cases j with
  | none => rfl
  | some j =>
    by_cases e : j=i
    · subst j;simp [ticketRoles,padFun,splitPair,afterPair]
    simp [ticketRoles,padFun,splitPair,e]

theorem spliceActual (i : I) (U : I → Finset Ticket) (sel : U i = batchOf H)
    (free : Exposed k (p.val+1+g) H)
    (small : p.val < 36) (u : g ≤ 8) (pre : p.val+1+g < 44)
    (start : ∀ y ∈ U i, (firstFrame k x p.val).atSite g
      ((Event.path k y).site (p.val+1+g)) (1024+size g))
    :
    (∑ a ∈ Fintype.piFinset U, avg (finalMean (Event.path k x) (Event.path k ∘ a))) *
       (U i).card ≤ (∑ a ∈ Fintype.piFinset (padSet U i), avg (finalMean (Event.path k x)
          (fun j => ticketRoles k x p g i j (a j)))) := by
  let t := p.val+1+g
  let out := (firstFrame k x p.val).turnBit false
  let F := fun a : Option I → Ticket => avg (finalMean (Event.path k x)
     (fun j => ticketRoles k x p g i j (a j)))
  have closed : ∀ z ∈ U i ×ˢ U i, twins t out z ∈ U i ×ˢ U i := by
    rw [sel];exact twinsMem out free
  have q := padSum U i (twins t out) closed (twinsSelf out (by unfold t;omega)) F
  change _ ≤ ∑ a ∈ Fintype.piFinset (padSet U i), F a
  rw [← q,sum_product,sum_mul]
  refine sum_le_sum fun a ha => ?_
  rw [mul_comm,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  have le := physicalMean (P:=Event.path k ∘ a) i (a i,y) u small pre
    (start (a i) (Fintype.mem_piFinset.mp ha i)) rfl
  rw [splitAsRoles (k:=k) (x:=x) (p:=p) (g:=g) i (a,y)] at le
  exact le
#print axioms spliceActual
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Paired
variable {I X A : Type} [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]
    {i : I} {w : Path}

def sliced (U : I → Finset X) (i : I) (f : X → A) (a : A) : Option I → Finset X
  | none => (U i).filter (fun x => f x=a)
  | some j => U j

theorem sliceGroup (U : I → Finset X) (f : X → A) (F : (Option I → X) → ℚ) :
    (∑ z ∈ Fintype.piFinset (padSet U i), F z) =
      ∑ a : A, ∑ z ∈ Fintype.piFinset (sliced U i f a), F z := by
  let B := Fintype.piFinset (padSet U i)
  have eq (a : A) : Fintype.piFinset (sliced U i f a) =
      B.filter (fun z => f (z none) = a) := by
    ext z
    rw [Fintype.mem_piFinset,mem_filter,Fintype.mem_piFinset]
    constructor
    · intro h
      refine ⟨?_,(mem_filter.mp (h none)).2⟩
      rintro (_|j)
      · exact (mem_filter.mp (h none)).1
      exact h (some j)
    rintro ⟨h,e⟩ (_|j)
    · exact mem_filter.mpr ⟨h none,e⟩
    exact h (some j)
  simp_rw [eq,sum_filter]
  rw [sum_comm]
  simp [B]

theorem groupedPrice (U : I → Finset X) (f : X → A)
    (P : Option I → X → Path)
    (st : A → Option I → Status) (M r : A → Option I → ℚ)
    (h : ∀ a j, Flex.Input (P j) w (sliced U i f a j) (st a j)
      (fun b => if b then M a j*r a j else M a j)) :
    (∑ z ∈ Fintype.piFinset (padSet U i), avg (finalMean w (fun j => P j (z j)))) ≤
      ∑ a : A, (∏ j, M a j)*trailPrice (st a) (r a) := by
  rw [sliceGroup U f]
  exact sum_le_sum fun a _ => taggedPrice _ _ _ _ _ (h a)
#print axioms groupedPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Partial.Flex Reentry.Paired
variable {p : Fin 44} {g : ℕ} {H : Ticket → Prop}

theorem lateSlice (late : 36 ≤ p.val+1+g) (early : p.val+1+g ≤ 44)
    (free : Exposed k (p.val+1+g) H) :
    Sparse (carry k x p g) blank (batchOf H) 36
      (((batchOf H).card:ℚ)*2^(p.val+1+g-36)) := by
  intro V sub e
  have sp := sparseCarry (x:=x) free V sub (by
    intro a ha b hb
    exact ⟨rfl,fun i l h => (e a ha b hb).2 i (by omega) h⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right sp (show (0:ℚ) ≤ 2^(p.val+1+g-36) by positivity))
  rw [mul_assoc,←pow_add,show 44-(p.val+1+g)+(p.val+1+g-36)=44-36 by omega]

theorem lateFixed (hi : p.val ≤ 35) (late : 36 ≤ p.val+1+g) (a b : Ticket) :
    (carry k x p g a).site 36 = (carry k x p g b).site 36 := by
  let t := 36-(p.val+1)
  have ht : p.val+1+t=36 := by unfold t;omega
  have q (y : Ticket) : (firstFrame k x p.val).atSite t
      ((carry k x p g y).site 36) (size t - Bool.toNat false) := by
    have e := walking (j:=p.val) (k:=k) (x:=x) (Event.path k y) false
      (!((firstFrame k x p.val).turnBit (Event.turn y (p.val+1+g)))) (by omega : t ≤ g)
    rw [ht] at e
    exact e
  exact samePoint (q a) (q b)

def liveBit (a : Site) (w : Path) : Status :=
  if a=w.site 36 then .centered else .pending

def liveRate (s : Status) : ℚ := if s=.centered then 1 else 1/2^8

theorem sliceInput (lo : 32 ≤ p.val) (hi : p.val ≤ 35) {M : ℚ}
    (V : Finset Ticket) (sp : Sparse (carry k x p g) blank V 36 M)
    (z : Site) (fixed : ∀ a ∈ V, (carry k x p g a).site 36=z) :
    let s := liveBit z (Event.path k x)
    Input (carry k x p g) (Event.path k x) V s
      (fun b => if b then M*liveRate s else M) := by
  unfold liveBit
  split
  next eq =>
    simpa only [liveRate,if_pos rfl,if_true,mul_one,ite_self] using
      (centerInput sp (w:=Event.path k x) (fun a e => (fixed a e).trans eq))
  next ne =>
    exact carryOff lo hi V sp (fun a ha b hb => (fixed a ha).trans (fixed b hb).symm)
      (fun a ha q => ne ((fixed a ha).symm.trans q))
#print axioms sliceInput
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial Reentry.Partial.Flex
variable {p : Fin 44} {g : ℕ} {H : Ticket → Prop}

def sliceCode (k : Fin 3) (x : Ticket) (p : Fin 44) (g : ℕ) (y : Ticket) :=
  read (carry k x p g y) (min 36 (p.val+1+g)) (36-(p.val+1+g))

def slicePos (k : Fin 3) (x : Ticket) (p : Fin 44) (g : ℕ)
    (b : Bits (36-(p.val+1+g))) : Site :=
  let s := min 36 (p.val+1+g)
  let l := 36-(p.val+1+g)
  ⟨(((carry k x p g x).site s).val * 2^l + encode l b) % 2049,Nat.mod_lt _ (by decide)⟩

theorem sliceExact (hi : p.val ≤ 35) (y : Ticket) :
    (carry k x p g y).site 36 = slicePos k x p g (sliceCode k x p g y) := by
  let s := min 36 (p.val+1+g)
  let r := s-(p.val+1)
  have ht : p.val+1+r=s := by unfold r s;omega
  have q (z : Ticket) : (firstFrame k x p.val).atSite r
      ((carry k x p g z).site s) (size r - Bool.toNat false) := by
    have e := walking (j:=p.val) (k:=k) (x:=x) (Event.path k z) false
      (!((firstFrame k x p.val).turnBit (Event.turn z (p.val+1+g))))
      (by unfold r s;omega : r ≤ g)
    rw [ht] at e
    exact e
  have step := position (carry k x p g y) s (36-(p.val+1+g))
  rw [show s+(36-(p.val+1+g))=36 by unfold s;omega,samePoint (q y) (q x)] at step
  exact Fin.ext step

def sliceMass (p : Fin 44) (g : ℕ) (M : ℚ) :=
  M*2^(p.val+1+g-36)*(1/2^(36-(p.val+1+g)))

theorem sliceValid (lo : 32 ≤ p.val) (hi : p.val ≤ 35) (early : p.val+1+g ≤ 44)
    (free : Exposed k (p.val+1+g) H) (b : Bits (36-(p.val+1+g))) :
    let s := liveBit (slicePos k x p g b) (Event.path k x)
    let V := (batchOf H).filter (fun y => sliceCode k x p g y=b)
    let M := sliceMass p g (batchOf H).card
    Input (carry k x p g) (Event.path k x) V s
      (fun e => if e then M*liveRate s else M) := by
  let V := (batchOf H).filter (fun y => sliceCode k x p g y=b)
  have eq (y : Ticket) (m : y ∈ V) : (carry k x p g y).site 36 = slicePos k x p g b := by
    rw [sliceExact hi,(mem_filter.mp m).2]
  refine sliceInput lo hi V ?_ _ eq
  unfold sliceMass
  rcases le_total (p.val+1+g) 36 with a|a
  · rw [Nat.sub_eq_zero_of_le a,pow_zero,mul_one]
    exact carrySlice lo free a V (filter_subset ..) (fun y h z j => (eq y h).trans (eq z j).symm)
  rw [Nat.sub_eq_zero_of_le a,pow_zero,one_div,inv_one,mul_one]
  exact sparseMono _ (lateSlice (x:=x) a early free) (filter_subset ..) le_rfl
#print axioms sliceValid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Paired
variable {I : Type} [Fintype I] [DecidableEq I] {p : Fin 44} {g : ℕ} {H : Ticket → Prop}

def oldFee (p : Fin 44) (g : ℕ) : ℚ := 1/2^(min (43-p.val) 10-(g+1))

theorem liftedPrice (i : I) (U : I → Finset Ticket) (sel : U i = batchOf H)
    (free : Exposed k (p.val+1+g) H) (later : Exposed k (p.val+1+g+1) H)
    (lo : 32 ≤ p.val) (hi : p.val ≤ 35) (u : g ≤ 8) (pre : p.val+1+g < 44)
    (start : ∀ y ∈ U i, (firstFrame k x p.val).atSite g
      ((Event.path k y).site (p.val+1+g)) (1024+size g))
    (st : I → Status) (M r : I → ℚ)
    (h : ∀ j, j ≠ i → Flex.Input (Event.path k) (Event.path k x) (U j)
      (st j) (fun b => if b then M j*r j else M j)) :
    let C := ((U i).card:ℚ)
    let A := fun b => liveBit (slicePos k x p g b) (Event.path k x)
    let S := fun b (j : Option I) => j.elim (A b) (fun a => if a=i then .pending else st a)
    let B := fun (_ : Bits (36-(p.val+1+g))) (j : Option I) =>
      j.elim (sliceMass p g C) (fun a => if a=i then C else M a)
    let R := fun b (j : Option I) => j.elim (liveRate (A b)) (fun a => if a=i then oldFee p g else r a)
    (∑ a ∈ Fintype.piFinset U, avg (finalMean (Event.path k x) (Event.path k ∘ a))) * C ≤
      ∑ b, (∏ j, B b j)*trailPrice (S b) (R b) := by
  intro C A S B R
  refine (spliceActual (x:=x) i U sel free (by omega) u pre start).trans
    (groupedPrice U (sliceCode k x p g) _ S B R ?_)
  intro b j
  cases j with
  | none =>
    simp only [ticketRoles,sliced,S,B,R,A,C,Option.elim,sel]
    exact sliceValid (x:=x) lo hi pre.le free b
  | some j =>
    by_cases e : j=i
    · subst j
      simp only [ticketRoles,sliced,S,B,R,C,Option.elim,if_pos rfl,if_true,sel]
      exact oldInput (x:=x) lo hi u pre later
    simp only [ticketRoles,sliced,S,B,R,Option.elim,if_neg e]
    exact h j e
#print axioms liftedPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
