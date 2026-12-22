import Uniform2754ChainLateProofDpDirectBundleDigits

namespace Uniform2754.DirectKernel
open Finset Alias29.Radix
set_option maxHeartbeats 1800000

/-- A single copy of each continuation is enough. At a fixed degree each
rate can meet at most one continuation, including off-centre degrees. -/
theorem recoverCross {X Y : Type} [Fintype X] [Fintype Y] (R : ℕ)
    (x : X → ℕ) (y : Y → ℕ) (dx : X → ℕ) (dy : Y → ℕ)
    (unique : Function.Injective dx) {cap : ℕ} (hv : ∀ i, x i ≤ cap)
    (small : cap * (∑ j, y j) < R) (n : ℕ) :
    unpack R (pack R x dx * pack R y dy) n =
      ∑ j, ∑ i, if dx i + dy j = n then x i * y j else 0 := by
  classical
  let w := fun p : Y × X => x p.2 * y p.1
  let d := fun p : Y × X => dx p.2 + dy p.1
  have eq : pack R x dx * pack R y dy = pack R w d := by
    unfold pack
    rw [Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun i _ => by simp only [w,d,pow_add]; ring
  let len := n + 1 + ∑ p, d p
  have all : ∀ p ∈ univ, d p ∈ range len := by
    intro p hp
    have z := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) hp
    exact mem_range.mpr (by unfold len; omega)
  have repr : pack R w d = encode R len (atDegree w d) := by
    rw [pack, ← sum_fiberwise_of_maps_to all, encode]
    refine sum_congr rfl fun k _ => ?_
    rw [atDegree, sum_mul]
    exact sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
  have form (k : ℕ) : atDegree w d k =
      ∑ j, ∑ i, if dx i + dy j = k then x i * y j else 0 := by
    rw [atDegree, sum_filter, Fintype.sum_prod_type]
  rw [eq, repr, ← form]
  refine extract R (Nat.zero_le _ |>.trans_lt small) len _ ?_ _ (by unfold len; omega)
  intro k _
  rw [form]
  refine lt_of_le_of_lt ?_ small
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases ex : ∃ i, dx i + dy j = k
  · obtain ⟨i, hi⟩ := ex
    rw [sum_eq_single i]
    · rw [if_pos hi]
      exact Nat.mul_le_mul_right _ (hv i)
    · intro q _ hq
      exact if_neg fun e => hq (unique (Nat.add_right_cancel (e.trans hi.symm)))
    · simp
  · push Not at ex
    simp [ex]

variable {G L M : ℕ}

def groupIndex (p : Fin G × Fin L) := p.1.val * L + p.2.val
def rateIndex (G : ℕ) (p : Fin M × Fin L) := p.1.val * G * L + (L-1-p.2.val)

theorem groupUnique : Function.Injective (groupIndex (G := G) (L := L)) := by
  rintro ⟨a,i⟩ ⟨b,j⟩ eq
  simp only [groupIndex] at eq
  have e : a.val = b.val := by
    rcases lt_trichotomy a.val b.val with h|h|h
    · have z := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at z
      omega
    · exact h
    · have z := Nat.mul_le_mul_right L (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at z
      omega
  rw [e] at eq
  exact Prod.ext (Fin.ext e) (Fin.ext (Nat.add_left_cancel eq))

theorem gridAddress (h g : Fin G) (i j : Fin L) (a e : Fin M) :
    groupIndex (h,i) + rateIndex G (a,j) = (e.val*G+g.val)*L+(L-1) ↔
      a = e ∧ h = g ∧ i = j := by
  simp only [groupIndex, rateIndex]
  rw [show h.val*L+i.val+(a.val*G*L+(L-1-j.val)) =
    (a.val*G+h.val)*L+i.val+(L-1-j.val) by ring]
  let x : Fin (M*G) := ⟨a.val*G+h.val, by
    have z := Nat.mul_le_mul_right G a.isLt
    rw [Nat.succ_mul] at z
    omega⟩
  let y : Fin (M*G) := ⟨e.val*G+g.val, by
    have z := Nat.mul_le_mul_right G e.isLt
    rw [Nat.succ_mul] at z
    omega⟩
  have same : x = y ↔ a = e ∧ h = g := by
    constructor
    · intro eq
      have t : (a,h) = (e,g) := groupUnique (congrArg Fin.val eq)
      exact ⟨congrArg Prod.fst t,congrArg Prod.snd t⟩
    rintro ⟨rfl,rfl⟩
    rfl
  exact (alignment y x i j).trans (by rw [same, and_assoc, eq_comm (a:=j)])

def gridRates (R G : ℕ) (a : Fin M → Fin L → ℕ) :=
  pack R (fun p : Fin M × Fin L => a p.1 p.2) (rateIndex G)

theorem gridDigit (bits : ℕ) (v : Fin G → Fin L → ℕ) (a : Fin M → Fin L → ℕ)
    {cap : ℕ} (hv : ∀ g i, v g i ≤ cap)
    (room : cap * (∑ e, ∑ j, a e j) < 2^bits) (e : Fin M) (g : Fin G) :
    slice bits ((e.val*G+g.val)*L+(L-1)) (bundle (2^bits) v * gridRates (2^bits) G a) =
      ∑ j, v g j * a e j := by
  have vx : bundle (2^bits) v =
      pack (2^bits) (fun p : Fin G × Fin L => v p.1 p.2) groupIndex := by
    rw [pack, Fintype.sum_prod_type]; rfl
  rw [slice_eq, vx, gridRates, recoverCross _ _ _ _ _ groupUnique
    (fun p => hv p.1 p.2) (by rw [Fintype.sum_prod_type]; exact room)]
  simp only [Fintype.sum_prod_type, gridAddress]
  rw [sum_eq_single e]
  · refine sum_congr rfl fun j _ => ?_
    rw [sum_eq_single g]
    · simp
    · intro h _ ne
      simp [ne]
    · simp
  · intro t _ ne
    simp [ne]
  · simp

#print axioms gridDigit
end Uniform2754.DirectKernel
