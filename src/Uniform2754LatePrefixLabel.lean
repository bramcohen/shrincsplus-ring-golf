import Uniform2754LatePrefixLanes

/-! Match the decoded profile to the final counters and flags. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

open Batch Return.OrbitBill

theorem decoded_bit (h : Legal k x y tr) (a b : ℕ) :
    let D := decode k x y tr
    bit D.R (observed k x y tr (j+1)) D.d a b =
      present (∃ u, a ≤ u ∧ u < b ∧ finalExtra k x y tr u) := by
  let D := decode k x y tr
  let r := observed k x y tr (j+1)
  have oddGap (i : Fin n) (m : i ∈ D.R) :
      (D.d i).natAbs ≠ 1 ↔ 2 ≤ (gap k x (y i) (r i)).natAbs := by
    obtain ⟨_,de,nz⟩ := decoded_lane h m
    change (decode k x y tr |>.d i).natAbs ≠ 1 ↔ _
    rw [de,signed_abs]
    unfold r
    omega
  have iff : (odd D.R r D.d a b).Nonempty ↔ ∃ u, a ≤ u ∧ u < b ∧ finalExtra k x y tr u := by
    constructor
    · rintro ⟨i,hit⟩
      obtain ⟨mem,extra⟩ := mem_filter.mp hit
      obtain ⟨m,lo,hi⟩ := mem_filter.mp mem
      have big := (oddGap i m).mp extra
      obtain ⟨off,pos⟩ := decoded_R.mp m
      obtain ⟨u,eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
      change r i = u+1 at eq
      rw [eq] at big lo hi
      exact ⟨u,by omega,by omega,i,off,eq,big⟩
    · rintro ⟨u,lo,hi,i,off,eq,big⟩
      have m : i ∈ D.R := decoded_R.mpr ⟨off,by rw [eq]; omega⟩
      change r i = u+1 at eq
      exact ⟨i,mem_filter.mpr ⟨mem_filter.mpr ⟨m,by rw [eq]; omega,by rw [eq]; omega⟩,
        (oddGap i m).mpr (by rw [eq];exact big)⟩⟩
  change bit D.R r D.d a b = _
  unfold bit present
  simp only [iff]

theorem decoded_label (h : Legal k x y tr) :
    let r := rowFor k n j
    let now := present (0 < finalCount k x y tr r.block)
    let tag := windowBit r (finalExtra k x y tr)
    (decode k x y tr).label j = packed n (finalCount k x y tr r.start)
      (now + tag 2 + tag 1) (if j%4 = 0 then tag 0 else 0) := by
  let r := rowFor k n j
  let D := decode k x y tr
  let d := observed k x y tr (j+1)
  have times (i : Fin n) (m : i ∈ D.R) : D.r i = d i := (decoded_lane h m).1
  have lanes (i : Fin n) : i ∈ D.R ↔ i ∉ active k x y tr (j+1) ∧ 0 < d i := decoded_R
  have up (i : Fin n) : d i ≤ r.last+1 := (lastObs_bound _ _ _).1
  have block : j - j%4 = r.block := by unfold r Row.block rowFor; dsimp; omega
  have recent := recent_eq (r:=r) lanes up
  have now := book_current (r:=r) lanes up
  dsimp only at recent
  rw [Pat.label,decoded_C,profileOf_congr times (fun i _ => rfl) j]
  simp only [profileOf,block,finalCount]
  rw [recent,now]
  simp only [D,d,decoded_bit h]
  unfold windowBit present
  simp only [Nat.reduceSub,Nat.reduceMul,Nat.sub_zero]
  first | rfl | congr 3 <;> split_ifs <;> first | rfl | contradiction

#print axioms decoded_label
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
