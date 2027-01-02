import Uniform2752InteriorJointLabels

/-! JointSwap2752. Exact joint substitution at a fixed descriptor roster. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
variable {k : Fin 3} {q : ℕ} {I : Type}

def putCol (k : Fin 3) (x : Ticket) (t : Column) : Ticket :=
  let z := draw k x
  (draw k).symm (z.1,z.2.1,t,z.2.2.2)

theorem colPut (k : Fin 3) (x : Ticket) (t : Column) :
    actualColumn k (putCol k x t) = t := by
  change (draw k (putCol k x t)).2.2.1 = t
  simp [putCol]

theorem putBack (k : Fin 3) (x : Ticket) : putCol k x (actualColumn k x) = x := by
  change (draw k).symm (draw k x) = x
  exact Equiv.symm_apply_apply _ _

theorem putTwice (k : Fin 3) (x : Ticket) (s t : Column) :
    putCol k (putCol k x s) t = putCol k x t := by
  simp [putCol]

abbrev Pins (I : Type) := (I → Column) × Column

def readCols (k : Fin 3) (f : I ↪ Fin q) (x : Bucket q × Ticket) : Pins I :=
  (fun i => actualColumn k (x.1 (f i)),actualColumn k x.2)

def putCols (k : Fin 3) (f : I ↪ Fin q) (x : Bucket q × Ticket) (t : Pins I) :
    Bucket q × Ticket :=
  (fun j => if h : ∃ i, f i = j then putCol k (x.1 j) (t.1 h.choose) else x.1 j,
    putCol k x.2 t.2)

theorem selectedCol (k : Fin 3) (f : I ↪ Fin q) (x : Bucket q × Ticket) (t : Pins I) (i : I) :
    (putCols k f x t).1 (f i) = putCol k (x.1 (f i)) (t.1 i) := by
  have h : ∃ j, f j = f i := ⟨i,rfl⟩
  simp only [putCols,dif_pos h,f.injective h.choose_spec]

theorem readPut (k : Fin 3) (f : I ↪ Fin q) (x : Bucket q × Ticket) (t : Pins I) :
    readCols k f (putCols k f x t) = t := by
  refine Prod.ext ?_ (colPut k x.2 t.2)
  funext i
  change actualColumn k ((putCols k f x t).1 (f i)) = t.1 i
  rw [selectedCol,colPut]

theorem putRead (k : Fin 3) (f : I ↪ Fin q) (x : Bucket q × Ticket) :
    putCols k f x (readCols k f x) = x := by
  refine Prod.ext ?_ (putBack k x.2)
  funext j
  by_cases h : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := h
    rw [selectedCol]
    exact putBack k _
  · simp [putCols,h]

theorem putPut (k : Fin 3) (f : I ↪ Fin q) (x : Bucket q × Ticket) (s t : Pins I) :
    putCols k f (putCols k f x s) t = putCols k f x t := by
  refine Prod.ext ?_ (putTwice k x.2 s.2 t.2)
  funext j
  by_cases h : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := h
    rw [selectedCol,selectedCol,selectedCol,putTwice]
  · simp [putCols,h]

def swapPins (k : Fin 3) (f : I ↪ Fin q) :
    (Bucket q × Ticket) × Pins I ≃ (Bucket q × Ticket) × Pins I where
  toFun z := (putCols k f z.1 z.2,readCols k f z.1)
  invFun z := (putCols k f z.1 z.2,readCols k f z.1)
  left_inv z := by simp only [putPut,putRead,readPut]
  right_inv z := by simp only [putPut,putRead,readPut]

theorem pinAvg [Fintype I] (k : Fin 3) (f : I ↪ Fin q) (t : (I → Column) × Column)
    (F : Bucket q × Ticket → ℚ)
    (pins : ∀ x, F x ≠ 0 → readCols k f x = t) :
    avg F = avg (fun x => F (putCols k f x t)) / 1020^(1+Fintype.card I) := by
  let G := fun z : (Bucket q × Ticket) × Pins I => F z.1
  have eq : avg F = avg (fun z : (Bucket q × Ticket) × Pins I => F (putCols k f z.1 z.2)) :=
    (Law.avg_fst (Y := Pins I) F).symm.trans (Law.avg_transport (swapPins k f) G).symm
  have card : (Fintype.card (Pins I) : ℚ) = 1020^(1+Fintype.card I) := by
    simp only [Pins,Fintype.card_prod,Fintype.card_fun,cardColumn,Nat.cast_mul,Nat.cast_pow]
    rw [pow_add,pow_one]
    norm_num [mul_comm]
  have inner (x : Bucket q × Ticket) :
      avg (fun y : Pins I => F (putCols k f x y)) = F (putCols k f x t) / 1020^(1+Fintype.card I) := by
    unfold avg
    have off (y : Pins I) (_ : y ∈ univ) (ne : y ≠ t) : F (putCols k f x y) = 0 := by
      by_contra nz
      exact ne ((readPut k f x y).symm.trans (pins _ nz))
    rw [card,sum_eq_single_of_mem t (mem_univ _) off]
  rw [eq,Law.avg_prod]
  simp_rw [inner]
  unfold avg
  rw [← Finset.sum_div]
  ring

def forcedDraw (S : Source k q) (c : Case) (u : Trace11) (z : Finset (Fin q) × Offsets)
    (t : Columns (finalState u).2.2.1.val z.2) (f : RosterFor q u z.2) : Draw q :=
  fun a r => Function.uncurry (fixedDraw S c u z t f)
    (putCols k f (a,r) (Sum.elim t.2.1 t.2.2,t.1))

theorem fixedAverage (S : Source k q) (c : Case) (u : Trace11) (z : Finset (Fin q) × Offsets)
    (t : Columns (finalState u).2.2.1.val z.2) (f : RosterFor q u z.2) :
    normalized k (fixedDraw S c u z t f) =
      normalized k (forcedDraw S c u z t f) /
        1020^(1+(finalState u).2.2.1.val+z.2.1.val) := by
  have h := pinAvg k f (Sum.elim t.2.1 t.2.2,t.1) (Function.uncurry (fixedDraw S c u z t f))
    (by
      rintro ⟨a,r⟩ nz
      obtain ⟨target,helpers⟩ := fixedPins S (c := c) (u := u) (z := z) (t := t)
        (f := f) (a := a) (r := r) nz
      exact Prod.ext (funext fun i => (helpers i).symm) target.symm)
  rw [Law.avg_prod,Law.avg_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,
    ← Nat.add_assoc] at h
  change avg (fun a => avg (fixedDraw S c u z t f a)) =
    avg (fun a => avg (forcedDraw S c u z t f a)) /
      1020^(1+(finalState u).2.2.1.val+z.2.1.val) at h
  unfold normalized
  rw [h]
  ring

#print axioms colPut
#print axioms putBack
#print axioms putTwice
#print axioms selectedCol
#print axioms readPut
#print axioms putRead
#print axioms putPut
#print axioms pinAvg
#print axioms fixedAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
