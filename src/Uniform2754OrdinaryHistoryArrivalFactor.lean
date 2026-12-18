import Uniform2754OrdinaryHistoryArrivalTail
import Alias29ContactsPairDuty
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1700000
set_option maxRecDepth 12000
variable {X : Type} {p : X → Path} {u b : ℕ} {key : X → Fin u}
    {w : Path} {Z : Finset X} {M : ℚ} {g : Status} {z : ℚ}

def extra (l : Role) (g : Status) (r : Choice) :=
  l = none ∧ g.live=false ∧ r.shape≠.dark

def single (u b : ℕ) (z : ℚ) (l : Role) (g : Status) (r : Choice) :=
  cost g u b false r * (if extra l g r then z else 1)

def factor (u b : ℕ) (z : ℚ) (l : Role) (g : Status) (f : Fin 4 → Bool) :=
  ∑ i, single u b z l g ((offers g u b f l).get i)

theorem asList (l : Role) (f : Fin 4 → Bool) :
    factor u b z l g f = ((offers g u b f l).map (single u b z l g)).sum := by
  unfold factor
  rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  change ((List.finRange (offers g u b f l).length).map
      ((single u b z l g) ∘ (offers g u b f l).get)).sum = _
  rw [←List.map_map,List.map_get_finRange]

theorem sumMul (L : List ℚ) (z : ℚ) : L.sum*z = (L.map (·*z)).sum := by
  induction L <;> simp_all [add_mul]

theorem free (hu : Width u) (old : History p key w Z b M g) (hz : 0 ≤ z)
    (off : g.live=false) (f : Fin 4 → Bool) :
    factor u b z none g f ≤ 1+z/32 := by
  rw [asList,offers,menu,off,if_neg Bool.false_ne_true]
  let L := active (starts u b)
  have no : Run.dark ∉ L := (menuSlots ⟨starts u b,by unfold starts;split_ifs <;> omega⟩).2
  change (((Run.dark :: L).map Choice.plain).map (single u b z none g)).sum ≤ _
  rw [List.map_map,List.map_cons,List.sum_cons]
  have head : (single u b z none g ∘ Choice.plain) .dark = 1 := by
    simp [single,extra,cost,Choice.shape]
  rw [head]
  apply add_le_add le_rfl
  have e : (L.map (single u b z none g ∘ Choice.plain)).sum =
      mass g u b (fun _ => false) * z := by
    unfold mass
    rw [sumMul,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r hr
    have ne : r ≠ .dark := fun h => no (h ▸ hr)
    simp [single,extra,Choice.shape,off,ne]
  rw [e]
  exact (mul_le_mul_of_nonneg_right (massSmall hu old off _) hz).trans (le_of_eq (by ring))

theorem center (u b : ℕ) (z : ℚ) (f : Fin 4 → Bool) :
    factor u b z none .centered f = 1 := by
  rw [asList]
  have nz (n : ℕ) : Run.initial n ≠ .dark := by simp
  norm_num [nz,offers,menu,Status.live,rootRuns,streaks,List.range_succ,single,extra,cost,
    Choice.shape,Status.rate,Run.atom,Run.streak,prepaid,Choice.radius,Run.wide]

def reserveCopies (r : Choice) := (r.shape.atom 1).copies * prepaid r.radius false

theorem reserveList : ∀ i : Fin 4, ∀ o d : Bool,
    ((Choice.reserved i.val o d).map reserveCopies).sum ≤ 128 ∧
    ∀ r ∈ Choice.reserved i.val o d,r.shape ≠ .dark := by decide +kernel

theorem reserveAux (hu : Width u) (old : History p key w Z b M g) (off : g.live=false)
    (l : Fin 4 × Bool) (L : List Choice) (nz : ∀ r ∈ L,r.shape ≠ .dark) :
    (L.map (single u b z (some l) g)).sum ≤ (8:ℚ)/4096/16 * (L.map reserveCopies).sum := by
  induction L with
  | nil => simp
  | cons r t ih =>
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,mul_add]
    apply add_le_add _ (ih fun x h => nz x (List.mem_cons_of_mem _ h))
    rw [single,cost,if_neg (nz r (by simp)),reserveCopies,Nat.cast_mul,
      if_neg (show ¬extra (some l) g r by simp [extra]),mul_one]
    apply le_trans (b:=(8:ℚ)/4096 * (r.shape.atom 1).copies /16 * prepaid r.radius false)
    · exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (slotSmall hu old off _) (by positivity)) (by norm_num))
        (by positivity)
    exact le_of_eq (by ring)

theorem reserved (hu : Width u) (old : History p key w Z b M g)
    (l : Fin 4 × Bool) (f : Fin 4 → Bool) :
    factor u b z (some l) g f ≤ 1/64 := by
  obtain ⟨i,o⟩ := l
  rw [asList,offers]
  split
  · norm_num
  rename_i h
  have off : g.live=false := Bool.eq_false_iff.mpr (not_or.mp h).1
  obtain ⟨a,b⟩ := reserveList i o (f i)
  apply (reserveAux hu old off _ _ b).trans
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr a) (by norm_num))
  norm_num

#print axioms free
#print axioms center
#print axioms reserved
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
