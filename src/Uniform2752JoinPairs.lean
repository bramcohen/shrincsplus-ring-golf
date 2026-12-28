import Uniform2752JoinReuse

/-! Apply both enumeration orders to actual input lists. The child values
can be arbitrary. On lists without repeated values, the two orders each
yield distinct ordered payloads. -/

namespace Uniform2752.JoinPairs
open Uniform2752.JoinReuse
set_option autoImplicit false

variable {V B : Type} [Inhabited V] (L R : List V) (agree : V → V → Bool)
  (pack : V → V → B)

def atPair {A : Type} (f : V → V → A) (p : Pair) :=
  f (L[p.1]?.getD default) (R[p.2]?.getD default)

def order (batch : Bool) : List Pair :=
  let ok := atPair L R agree
  if batch then rows ok (List.range L.length) (List.range R.length)
  else (List.range (L.length + R.length)).flatMap (step ok L.length R.length)

def payloads (batch : Bool) := (order L R agree batch).map (atPair L R pack)

theorem order_nodup (batch : Bool) : (order L R agree batch).Nodup := by
  cases batch with
  | false =>
    let A := order L R agree false
    have h : (A.take A.length).Nodup :=
      first_nodup (atPair L R agree) L.length R.length A.length
    rw [List.take_length] at h
    exact h
  | true => exact rows_nodup _ List.nodup_range List.nodup_range

theorem mem_rows (p : Pair) :
    p ∈ order L R agree true ↔
      p.1 < L.length ∧ p.2 < R.length ∧ atPair L R agree p = true := by
  rcases p with ⟨a,b⟩
  simp [order, rows, List.mem_flatMap, List.mem_filter, List.mem_map]

theorem valid (batch : Bool) {p : Pair} (h : p ∈ order L R agree batch) :
    p.1 < L.length ∧ p.2 < R.length := by
  cases batch with
  | true =>
    have e := (mem_rows L R agree p).mp h
    exact ⟨e.1,e.2.1⟩
  | false =>
    have e := (rectangle (atPair L R agree) L.length R.length _ p).mp h
    exact ⟨e.1,e.2.1⟩

private theorem index_eq {A : List V} (h : A.Nodup) {i j : ℕ}
    (hi : i < A.length) (hj : j < A.length)
    (e : A[i]?.getD default = A[j]?.getD default) : i = j := by
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at e
  exact congrArg Fin.val ((h.get_inj_iff (i := ⟨i,hi⟩) (j := ⟨j,hj⟩)).mp e)

theorem distinct (batch : Bool) (hl : L.Nodup) (hr : R.Nodup)
    (inj : ∀ a b c d, pack a b = pack c d → a = c ∧ b = d) :
    (payloads L R agree pack batch).Nodup := by
  apply (List.nodup_map_iff_inj_on (order_nodup L R agree batch)).mpr
  intro p hp q hq e
  obtain ⟨pl,pr⟩ := valid L R agree batch hp
  obtain ⟨ql,qr⟩ := valid L R agree batch hq
  obtain ⟨l,r⟩ := inj _ _ _ _ e
  exact Prod.ext (index_eq hl pl ql l) (index_eq hr pr qr r)

/-- Characterize recovery in terms of the child values alone. -/
theorem recovery (z : B) :
    z ∈ payloads L R agree pack true ↔
      ∃ x ∈ L, ∃ y ∈ R, agree x y = true ∧ pack x y = z := by
  rw [payloads, List.mem_map]
  constructor
  · rintro ⟨p,hp,e⟩
    obtain ⟨hl,hr,h⟩ := (mem_rows L R agree p).mp hp
    unfold atPair at h e
    rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at h e
    exact ⟨_,List.getElem_mem hl,_,List.getElem_mem hr,h,e⟩
  · rintro ⟨x,hx,y,hy,h,e⟩
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
    refine ⟨(i.val,j.val), (mem_rows L R agree _).mpr ⟨i.isLt,j.isLt,?_⟩,?_⟩
    · simp only [atPair, List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt]
      exact h
    · simp only [atPair, List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt]
      exact e

#print axioms order_nodup
#print axioms distinct
#print axioms recovery
end Uniform2752.JoinPairs
