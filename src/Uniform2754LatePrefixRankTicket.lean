import Uniform2754LatePrefixRankStrip

/-!
Split route bits from the digit tests. Masks, terminal tests and the trace
weight may depend on the entire route sample.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.RankMask
open Finset Contacts Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000

abbrev RawRoute := _root_.Alias29.Digest.Route

def vectorOf (x : Ticket) : Vector11 := (splitRanks x.2).1

def ticketSplit : Ticket ≃ RawRoute × Vector11 × Fin 255 :=
  Equiv.prodCongr (Equiv.refl _) splitRanks

variable {I : Type} [Fintype I] [DecidableEq I]

def bucketSplit : (I → Ticket) ≃ (I → RawRoute) × (I → Vector11) × (I → Fin 255) where
  toFun y := (fun i => (y i).1, fun i => vectorOf (y i), fun i => (splitRanks (y i).2).2)
  invFun u i := ticketSplit.symm (u.1 i, u.2.1 i, u.2.2 i)
  left_inv y := funext fun i => ticketSplit.symm_apply_apply (y i)
  right_inv u := by
    have h (i : I) := ticketSplit.apply_symm_apply (u.1 i, u.2.1 i, u.2.2 i)
    exact Prod.ext (funext fun i => congrArg Prod.fst (h i))
      (Prod.ext (funext fun i => congrArg (fun q => q.2.1) (h i))
        (funext fun i => congrArg (fun q => q.2.2) (h i)))

theorem mean_split {X A B C : Type} [Fintype X] [Fintype A] [Fintype B] [Fintype C]
    [Nonempty C] (e : X ≃ A × B × C) (f : A → B → ℚ) :
    avg (fun x => f (e x).1 (e x).2.1) = avg (fun a => avg (f a)) := by
  rw [avgCongr e, avgProd]
  simp_rw [Equiv.apply_symm_apply]
  apply congrArg avg
  funext a
  rw [avgProd]
  simp only [avgConst]

theorem mean_swap {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  unfold avg
  rw [←sum_div, ←sum_div, sum_comm, div_div, div_div, mul_comm]

theorem joint_split (f : RawRoute → (I → RawRoute) → Vector11 → (I → Vector11) → ℚ) :
    avg (fun x : Ticket => avg (fun y : I → Ticket =>
      f x.1 (fun i => (y i).1) (vectorOf x) (vectorOf ∘ y))) =
    avg (fun a => avg (fun u => avg (fun z => avg (f a u z)))) := by
  have inner (x : Ticket) := mean_split (bucketSplit (I:=I))
    (fun u v => f x.1 u (vectorOf x) v)
  refine Eq.trans (congrArg avg (funext inner)) ?_
  refine Eq.trans (mean_split ticketSplit (fun a z => avg fun u => avg (f a u z))) ?_
  exact congrArg avg (funext fun a => mean_swap (fun z u => avg (f a u z)))

structure Tests (I : Type) where
  eligible : Fin 11 → I → Finset (Fin 4)
  required : Fin 11 → Finset (Fin 4)
  forbidden : Fin 11 → Finset (Fin 4)

def Tests.cost (q : Tests I) : ℚ :=
  ∏ b : Fin 11, price (digitTest b.val) (q.eligible b) (q.required b) (q.forbidden b)

def Tests.ok (q : Tests I) := stripEvent q.eligible q.required q.forbidden

theorem ticketPrice (tests : RawRoute → (I → RawRoute) → Tests I)
    (weight : RawRoute → (I → RawRoute) → ℚ) :
    avg (fun x : Ticket => avg (fun y : I → Ticket =>
      weight x.1 (fun i => (y i).1) *
        Masks.ind ((tests x.1 (fun i => (y i).1)).ok (vectorOf x) (vectorOf ∘ y)))) =
      avg (fun a => avg (fun u => weight a u * (tests a u).cost)) := by
  refine Eq.trans (joint_split (fun a u z v =>
    weight a u * Masks.ind ((tests a u).ok z v))) ?_
  simp_rw [avgTimes]
  exact congrArg avg (funext fun a => congrArg avg (funext fun u =>
    congrArg (weight a u * ·) (stripPrice (tests a u).eligible
      (tests a u).required (tests a u).forbidden)))

#print axioms ticketPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.RankMask
