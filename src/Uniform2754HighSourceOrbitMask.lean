import Uniform2754HighSourceOrbitPrefix
import Uniform2754HighSourcePrior
import Uniform2754HighSourceInitial
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 17000

namespace PriorMask
variable {n : ℕ}

abbrev Test := Ticket → Prop
def passed (L : List Test) (b : Bucket n) := ∀ f ∈ L,∃ j,f (b j)

def mask (f : Test) (W : Fin n → Ticket → ℚ) (j : Fin n) (a : Ticket) :=
  W j a * Masks.ind (¬f a)

def cost : List Test → (Fin n → Ticket → ℚ) → ℚ
  | [],W => ∏ j,avg (W j)
  | f::L,W => cost L W-cost L (mask f W)

theorem missed (f : Test) (W : Fin n → Ticket → ℚ) (b : Bucket n) :
    ∏ j,mask f W j (b j) = (∏ j,W j (b j))*Masks.ind (¬∃ j,f (b j)) := by
  unfold mask
  rw [prod_mul_distrib]
  by_cases e : ∃ j,f (b j)
  · obtain ⟨j,h⟩ := e
    have zero : Masks.ind (¬f (b j))=0 := by simp [Masks.ind,h]
    rw [prod_eq_zero (f:=fun l => Masks.ind (¬f (b l))) (mem_univ j) zero]
    simp [Masks.ind,show ∃ l,f (b l) from ⟨j,h⟩]
  have z : ∀ j,¬ f (b j) := not_exists.mp e
  simp [Masks.ind,z]

theorem calculate (L : List Test) (W : Fin n → Ticket → ℚ) :
    avg (fun b : Bucket n => Masks.ind (passed L b)*(∏ j,W j (b j))) = cost L W := by
  induction L generalizing W with
  | nil =>
    rw [cost,←HighSource.independent]
    simp [Masks.ind,passed]
  | cons f L ih =>
    rw [cost,←ih,←ih]
    unfold avg
    rw [←sub_div,←sum_sub_distrib]
    apply congrArg (· / _)
    refine sum_congr rfl fun b _ => ?_
    have r : passed (f::L) b ↔ (∃ j,f (b j)) ∧ passed L b := by simp [passed]
    rw [missed]
    by_cases h : ∃ j,f (b j) <;> simp [Masks.ind,r,h]

variable (k : Fin 3) (y : Ticket)

def send (t : ℕ) (a : Ticket) :=
  (Event.path k a).site (t+1)=Sibling (Event.path k y) t ∨
    (Sibling (Event.path k a) t=Sibling (Event.path k y) t ∧ Event.digits y t≤Event.digits a t)

def childHit (t : ℕ) (c : Bool) (a : Ticket) :=
  send k y t a ∨ Pair ((Event.path k a).site (t+1)) (step (Sibling (Event.path k y) t) c)

def tests (t : ℕ) :=
  if Event.width k * 2^(t+1) ≤ 1024 then [send k y t]
  else [childHit k y t false,childHit k y t true]

def allTests (t : ℕ) := (List.range t).flatMap (tests k y)

def directHere (b : Bucket n) (t : ℕ) :=
  Direct (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) t

def eitherHere (b : Bucket n) (t : ℕ) :=
  directHere k y b t ∨ Immediate (Event.tapes k b) (Event.path k y) t

theorem sendEq (b : Bucket n) (t : ℕ) :
    (∃ j,send k y t (b j)) ↔ directHere k y b t := by
  unfold send
  rw [exists_or]
  exact Iff.rfl

theorem passedAt (b : Bucket n) (t : ℕ) (lt : t<44) :
    passed (tests k y t) b ↔ eitherHere k y b t := by
  unfold tests
  split
  next h =>
    simp only [passed,List.forall_mem_singleton,sendEq]
    exact ⟨Or.inl,fun w => w.elim id (narrowDirect k y b t lt h)⟩
  simp only [passed,List.forall_mem_cons,childHit,exists_or,sendEq]
  unfold eitherHere Immediate
  rw [Bool.forall_bool]
  tauto

theorem allEq (b : Bucket n) (i : ℕ) (h : i≤44) :
    passed (allTests k y i) b ↔ ∀ t < i,eitherHere k y b t := by
  constructor
  · intro p t ht
    apply (passedAt k y b t (by omega)).mp
    intro f m
    exact p f (List.mem_flatMap.mpr ⟨t,List.mem_range.mpr ht,m⟩)
  intro p f m
  obtain ⟨t,a,c⟩ := List.mem_flatMap.mp m
  have l := List.mem_range.mp a
  exact (passedAt k y b t (by omega)).mpr (p t l) f c

theorem firstDiff (b : Bucket n) (i : ℕ) (hi : i<44) :
    Masks.ind (First (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) i) =
    Masks.ind (passed (allTests k y i) b) - Masks.ind (passed (allTests k y (i+1)) b) := by
  have eq : passed (allTests k y (i+1)) b ↔ passed (allTests k y i) b ∧ eitherHere k y b i := by
    rw [allEq k y b _ (by omega),allEq k y b _ hi.le]
    exact ⟨fun p => ⟨fun t m => p t (by omega),p i (by omega)⟩,fun p t m => by
      by_cases h : t=i
      · exact h.symm ▸ p.2
      exact p.1 t (by omega)⟩
  have a : First (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) i ↔
      passed (allTests k y i) b ∧ ¬eitherHere k y b i := by
    rw [allEq k y b _ hi.le]
    unfold First eitherHere directHere
    tauto
  by_cases q : passed (allTests k y i) b <;> by_cases z : eitherHere k y b i <;>
    simp [Masks.ind,a,eq,q,z]

theorem weighted (i : ℕ) (hi : i<44) (W : Fin n → Ticket → ℚ) :
    avg (fun b : Bucket n =>
      Masks.ind (First (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) i) *
      ∏ j,W j (b j)) = cost (allTests k y i) W - cost (allTests k y (i+1)) W := by
  simp_rw [firstDiff k y _ i hi,sub_mul]
  rw [←calculate,←calculate]
  unfold avg
  rw [sum_sub_distrib,sub_div]
#print axioms weighted
end PriorMask
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 17000

variable {n : ℕ} (k : Fin 3) (y : Ticket) (i : ℕ) (hi : i<44)

theorem testCount (t : ℕ) : (allTests k y t).length ≤ t+(t-4) := by
  induction t with
  | zero => simp [allTests]
  | succ t ih =>
    unfold allTests at *
    rw [List.range_succ,List.flatMap_append,List.length_append]
    by_cases q : t<4
    · have a : Event.width k * 2^(t+1) ≤ 1024 := by
        have w := (Event.limits k).2
        have u : (2:ℕ)^(t+1) ≤ 16 := by interval_cases t <;> decide
        exact (Nat.mul_le_mul w u).trans (by decide)
      simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,tests,if_pos a,List.length_cons,List.length_nil]
      omega
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,tests]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega

structure Factor (m : ℕ) where
  spare : Ticket → ℚ
  W : Fin m → Ticket → ℚ

def evaluate (f : Factor n) (b : Bucket n) (z : Ticket) :=
  f.spare z * ∏ j,f.W j (b j)

def value (f : Factor n) := avg f.spare * (cost (allTests k y i) f.W-cost (allTests k y (i+1)) f.W)

include hi in
theorem factor (f : Factor n) :
    avg (fun b : Bucket n =>
      Masks.ind (First (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) i) *
      avg (evaluate f b)) = value k y i f := by
  unfold value
  rw [←weighted k y i hi,←avgMultiple]
  refine congrArg avg (funext fun b => ?_)
  have eq : avg (evaluate f b) = avg f.spare * ∏ j,f.W j (b j) := by
    unfold avg evaluate
    rw [←sum_mul,div_mul_eq_mul_div]
  rw [eq,mul_left_comm]

structure Mixture (m : ℕ) where
  count : ℕ
  component : Fin count → Factor m

def bill (M : Mixture n) (b : Bucket n) (z : Ticket) :=
  ∑ a,evaluate (M.component a) b z

def total (M : Mixture n) := ∑ a,value k y i (M.component a)

include hi in
theorem mixture (M : Mixture n) :
    avg (fun b : Bucket n =>
      Masks.ind (First (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) i) *
      avg (bill M b)) = total k y i M := by
  unfold bill total
  simp_rw [avgSeries,Finset.mul_sum]
  rw [avgSeries]
  exact sum_congr rfl fun a _ => factor k y i hi (M.component a)

abbrev Decomposition (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u) (n : ℕ) :=
  ∀ a d s e,Fin 6 → Fin (C a d s e).count → Mixture (n-3)

variable (u : Joint.Query) (C : Programs (firstFrame k y i) k (i+1) u)
    (M : Decomposition k y i u C n)

def families : Ticket → Demands u C (n-3) :=
  fun z a d s e g j r => bill (M a d s e g j) r z

include hi in
theorem factorBudget (p : ℕ → ℚ) (x : Bucket 3)
    (each : ∀ a d,a+d≤u.total → ∀ s e,e ∈ Joint.terms → ∀ g j,
      booked (C a d s e).P ((C a d s e).L j) ((C a d s e).A j) g x →
      let fee := total k y i (M a d s e g j)
      0 ≤ fee ∧ (n.descFactorial 3:ℚ)*(threeRate k i ^ 3 * fee) ≤
        p (a+u.extra)*dated u a d*(C a d s e).w j) :
    prefixBill k i y u p C
      (blend k i y u C (remainderBill (n:=n) k i y u C (families k y i u C M))) x := by
  apply residualBudget
  intro a d h s e m g j live
  have q := each a d h s e m g j live
  dsimp only at q ⊢
  rw [←mixture k y i hi] at q
  exact q
#print axioms testCount
#print axioms factorBudget
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask
