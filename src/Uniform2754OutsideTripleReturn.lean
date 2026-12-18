import Uniform2754OrdinaryHistorySplitThree
import Uniform2754OrdinaryHistoryBoxes
import Uniform2754OrdinaryHistoryPositive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns
open Finset Contacts Cover Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 14000

abbrev Draw := Fin 3 → Ticket
variable {n : ℕ}

def replace (v : Names n) (a : Bucket n) (x : Draw) : Bucket n := fun h =>
  if m : ∃ i, v.2 i = h then x m.choose else a h

@[simp] theorem at_name (v : Names n) (a : Bucket n) (x : Draw) (i : Fin 3) :
    replace v a x (v.2 i) = x i := by
  have h : ∃ l, v.2 l = v.2 i := ⟨i,rfl⟩
  rw [replace,dif_pos h,v.2.injective h.choose_spec]

def exchange (v : Names n) (z : Bucket n × Draw) : Bucket n × Draw :=
  (replace v z.1 z.2, z.1 ∘ v.2)

theorem involutive (v : Names n) : Function.Involutive (exchange v) := by
  rintro ⟨a,x⟩
  apply Prod.ext
  · funext h
    change replace v (replace v a x) (a ∘ v.2) h = a h
    by_cases h' : ∃ i, v.2 i = h
    · obtain ⟨i,rfl⟩ := h'
      rw [at_name]; rfl
    simp [replace,h']
  funext i
  exact at_name v a x i

theorem resample (v : Names n) (f : Bucket n → ℚ) :
    avg f = avg (fun a : Bucket n => avg fun x : Draw => f (replace v a x)) := by
  let e := (involutive v).toPerm
  have h := avgCongr e (fun z : Bucket n × Draw => f z.1)
  rw [avgProd,avgProd (fun b => f (e.symm b).1)] at h
  simp only [avgConst] at h
  exact h

def hits (j : ℕ) (k : Fin 3) (v : Names n) (a : Bucket n) (r : Ticket) (x : Draw) :=
  pins j k (replace v a x) r v

def count (j : ℕ) (k : Fin 3) (v : Names n) (a : Bucket n) (r : Ticket) : ℚ :=
  ∑ x : Draw, Masks.ind (hits j k v a r x)

def charge (k : Fin 3) (F : Bucket n → Ticket → ℚ) : ℚ :=
  Load.unitCap k * avg (fun r : Ticket => avg (fun a : Bucket n => F a r / (Fintype.card Ticket:ℚ)^3))

theorem pin_eq (j : ℕ) (k : Fin 3) (v : Names n) :
    pinCost j k v = charge k (count j k v) := by
  rw [positiveExpansion,charge]
  apply congrArg (fun z => Load.unitCap k * avg z)
  funext r
  rw [←expandAt,resample v]
  apply congrArg avg
  funext a
  rw [avg,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow]
  rfl

theorem price (j : ℕ) (k : Fin 3) (v : Names n) (F : Bucket n → Ticket → ℚ)
    (paid : ∀ a r, count j k v a r ≤ F a r) : pinCost j k v ≤ charge k F := by
  rw [pin_eq,charge,charge]
  exact mul_le_mul_of_nonneg_left (avgMono fun r => avgMono fun a =>
    div_le_div_of_nonneg_right (paid a r) (by positivity)) (Load.capPos k)

#print axioms pin_eq
#print axioms price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Returns
