import Uniform2752InteriorBandEntryFit
import Uniform2752InteriorBandMatrix

/-! JointGather2752. Coordinatewise recovery, including missing entries. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Gather
open Uniform2752InteriorBandMatrix Uniform2752InteriorBandValue
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

def parts (K : Consts) (M : MatIn) (c : ℕ) : List Entry :=
  let cap := M.slots.foldl (fun p s => p * max K.cost s.fee) 1
  let xs := M.core.flatMap (coreParts K M) ++ M.tail.flatMap (tailParts K M cap)
  ((xs.filter (fun p => p.1 == c)).map (·.2))

def size (M : MatIn) := M.k + if M.book0 then 0 else 1

theorem plusZero (a : Allowance) : plus a ⟨0,0,0⟩ = a := by
  cases a
  simp [plus]

theorem plusAssoc (a b c : Allowance) : plus (plus a b) c = plus a (plus b c) := by
  simp [plus, add_assoc]

theorem addRates (den : ℕ) (m : Bool) (x y : Entry) :
    rates den m (add6 x y) = plus (rates den m x) (rates den m y) := by
  cases m <;> simp [rates, add6, plus, add_div]

theorem keep (den h : ℕ) (m : Bool) (xs : List Entry) :
    fees den h m (xs.filter fun e => e.h == h) = fees den h m xs := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    by_cases he : e.h = h
    · simp [List.filter_cons, fees, he, ih]
    · simp [List.filter_cons, fees, he, Ne.symm he, ih]

theorem foldRates (den h : ℕ) (m : Bool) (xs : List Entry)
    (ok : ∀ e ∈ xs, e.h = h) (a : Entry) (ha : a.h = h) :
    (xs.foldl add6 a).h = h ∧
    rates den m (xs.foldl add6 a) = plus (rates den m a) (fees den h m xs) := by
  induction xs generalizing a with
  | nil => exact ⟨ha,(plusZero _).symm⟩
  | cons e es ih =>
    have he := ok e (by simp)
    obtain ⟨dest, cost⟩ := ih (fun x hx => ok x (List.mem_cons_of_mem _ hx)) (add6 a e) ha
    rw [List.foldl_cons, cost, addRates, plusAssoc, fees, if_pos he.symm]
    exact ⟨dest,rfl⟩

def pick (xs : List Entry) (h : ℕ) : Option Entry :=
  match xs.filter (fun e => e.h == h) with
  | [] => none
  | e :: es => some (es.foldl add6 e)

theorem pickSpec (den h : ℕ) (m : Bool) (xs : List Entry) :
    (pick xs h = none ∧ fees den h m xs = ⟨0,0,0⟩) ∨
    ∃ e, pick xs h = some e ∧ e.h = h ∧ rates den m e = fees den h m xs := by
  have cost := keep den h m xs
  unfold pick
  cases eq : xs.filter (fun e => e.h == h) with
  | nil =>
    rw [eq] at cost
    exact Or.inl ⟨rfl,cost.symm⟩
  | cons e es =>
    have hit (x : Entry) (hx : x ∈ e :: es) : x.h = h := by
      rw [← eq] at hx
      exact beq_iff_eq.mp (List.mem_filter.mp hx).2
    have he := hit e (by simp)
    obtain ⟨dest, amt⟩ := foldRates den h m es
      (fun x hx => hit x (List.mem_cons_of_mem _ hx)) e he
    rw [eq, fees, if_pos he.symm] at cost
    exact Or.inr ⟨_,rfl,dest,amt.trans cost⟩

theorem keys (den h : ℕ) (m : Bool) (xs : List Entry) (ks : List ℕ) (nd : ks.Nodup) :
    fees den h m (ks.filterMap (pick xs)) =
      if h ∈ ks then fees den h m xs else ⟨0,0,0⟩ := by
  induction ks with
  | nil => simp [fees]
  | cons j js ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have recost := ih tail
    rcases pickSpec den j m xs with ⟨noneHere,empty⟩ | ⟨e,here,dest,price⟩
    · by_cases eq : h = j
      · subst eq
        simp [List.filterMap, noneHere, recost, fresh, empty]
      · simp [List.filterMap, noneHere, recost, eq]
    · by_cases eq : h = j
      · subst eq
        simp [List.filterMap, here, fees, dest, price, recost, fresh, plusZero]
      · simp [List.filterMap, here, fees, dest, recost, eq]

theorem feesGather (den h : ℕ) (m : Bool) (l : ℕ) (xs : List Entry) :
    fees den h m (gather l xs) =
      if h ≤ l then fees den h m xs else ⟨0,0,0⟩ := by
  change fees den h m ((List.range (l+1)).filterMap (pick xs)) = _
  rw [keys den h m xs _ List.nodup_range]
  simp [Nat.lt_succ_iff]

theorem matrixFees (den h : ℕ) (m : Bool) (K : Consts) (M : MatIn) (c : ℕ) :
    fees den h m ((matrix K M).getD c []) =
      if c < size M ∧ h ≤ M.l then fees den h m (parts K M c) else ⟨0,0,0⟩ := by
  change fees den h m (((List.range (size M)).map
    (fun n => gather M.l (parts K M n))).getD c []) = _
  by_cases hc : c < size M
  · rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map,
      List.getElem_range, feesGather]
    simp [hc]
  · have off : ((List.range (size M)).map
        (fun n => gather M.l (parts K M n))).length ≤ c := by simpa using not_lt.mp hc
    rw [List.getD, List.getElem?_eq_none off]
    simp [hc, fees]

#print axioms plusZero
#print axioms plusAssoc
#print axioms addRates
#print axioms keep
#print axioms foldRates
#print axioms pickSpec
#print axioms keys
#print axioms feesGather
#print axioms matrixFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands.Gather
