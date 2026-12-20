import Uniform2754LatePrefixPools

/-! Membership criteria for the enumerated plans. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
variable {n : ℕ} {r : Row} {t : ℕ} {s : State} {B : Finset (Fin n)} {d : Fin n → ℕ}
variable {m mode : ℕ} {a c : Bool} {i u : Fin n}

theorem idle_plan (P : Bool → Finset (Fin n)) (ok : idleOK r t s mode = true) :
    Plan.idle ∈ plans r t s m mode P := by
  unfold plans
  simp only [ok,if_true]
  split <;> simp

theorem add_plan {p : Plan n} {P : Bool → Finset (Fin n)} (lt : t < r.last)
    (mem : p ∈ additions r t s m P a) : p ∈ plans r t s m mode P := by
  unfold plans
  rw [if_neg (by simpa using lt.ne)]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,by cases a <;> simp,mem⟩)

theorem slot_ne (h : Inventory r t s B d) (mem : i ∈ pools r t B d a) :
    s.slots r a ≠ 0 := by
  rw [←pool_size h]
  exact (card_pos.mpr ⟨i,mem⟩).ne'

theorem direct_plan (h : Inventory r t s B d) (lt : t < r.last)
    (mem : i ∈ pools r t B d a) (age : enabled r t a 9 = true) (v f : Bool) :
    Plan.direct a i v f ∈ plans r t s m mode (pools r t B d) := by
  apply add_plan (a:=a) lt
  rw [additions,if_neg (slot_ne h mem),if_pos age]
  apply List.mem_append_left
  exact List.mem_flatMap.mpr ⟨i,mem_toList.mpr mem,by cases v <;> cases f <;> simp [directs]⟩

theorem pair_plan (h : Inventory r t s B d) (lt : t < r.last) (stay : m = s.center)
    (mem : i ∈ pools r t B d a) (age : enabled r t a 8 = true)
    (mem' : u ∈ pools r t B d c) (age' : enabled r t c 8 = true) (ne : u ≠ i) :
    Plan.pair a c i u ∈ plans r t s m mode (pools r t B d) := by
  have rest := mem_erase.mpr ⟨ne,mem'⟩
  have pos : 0 < restCount r s a c := by
    rw [←rest_size h c mem]
    exact card_pos.mpr ⟨_,rest⟩
  apply add_plan (a:=a) lt
  rw [additions,if_neg (slot_ne h mem)]
  apply List.mem_append_right
  rw [if_pos (by simp [stay,age])]
  refine List.mem_flatMap.mpr ⟨c,by cases c <;> simp,?_⟩
  rw [if_pos (by simp [age',pos])]
  exact List.mem_flatMap.mpr ⟨i,mem_toList.mpr mem,
    List.mem_map.mpr ⟨u,mem_toList.mpr rest,rfl⟩⟩

#print axioms pair_plan
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
