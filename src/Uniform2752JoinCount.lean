import Uniform2752JoinPairs
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod

/-! Relate the pre-cap recovery list length to the filtered product in
cntS. Slots may have equal residues. Only the slot lists must be nodup. -/

namespace Uniform2752.JoinCount
open Uniform2752.JoinPairs Finset
set_option autoImplicit false

variable {S V P : Type} [DecidableEq S] [Inhabited V]

omit [DecidableEq S] in
private theorem pos_eq {A : List S} (h : A.Nodup) {i j : ℕ}
    {hi : i < A.length} {hj : j < A.length} (e : A[i] = A[j]) : i = j :=
  congrArg Fin.val ((h.get_inj_iff (i := ⟨i,hi⟩) (j := ⟨j,hj⟩)).mp e)

/-- The logical streams and the slot streams have the same lengths.
The two tests agree pointwise under the slot-to-value correspondence. -/
theorem count (A B : List S) (L R : List V) (agree : V → V → Bool)
    (pack : V → V → P) (res : S → ℕ) (ha : A.Nodup) (hb : B.Nodup)
    (l : L.length = A.length) (r : R.length = B.length)
    (match_iff : ∀ i j (hi : i < A.length) (hj : j < B.length),
      agree (L.get ⟨i,by omega⟩) (R.get ⟨j,by omega⟩) = true ↔ res A[i] = res B[j]) :
    (payloads L R agree pack true).length =
      #{p ∈ A.toFinset ×ˢ B.toFinset | res p.1 = res p.2} := by
  rw [payloads, List.length_map, ← List.toFinset_card_of_nodup (order_nodup L R agree true)]
  have mem (p : ℕ × ℕ) :
      p ∈ (order L R agree true).toFinset ↔
      ∃ hi : p.1 < A.length, ∃ hj : p.2 < B.length, res A[p.1] = res B[p.2] := by
    rw [List.mem_toFinset, mem_rows]
    constructor
    · rintro ⟨hl,hr,e⟩
      refine ⟨by omega,by omega,(match_iff _ _ _ _).mp ?_⟩
      unfold atPair at e
      rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr] at e
      exact e
    · rintro ⟨ha,hb,e⟩
      have hl : p.1 < L.length := by omega
      have hr : p.2 < R.length := by omega
      refine ⟨hl,hr,?_⟩
      unfold atPair
      rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hr]
      exact (match_iff _ _ ha hb).mpr e
  have bounds (p : ℕ × ℕ) (h : p ∈ (order L R agree true).toFinset) :
      p.1 < A.length ∧ p.2 < B.length := by
    obtain ⟨x,y,_⟩ := (mem p).mp h
    exact ⟨x,y⟩
  refine card_bij (fun p hp => (A.get ⟨p.1,(bounds p hp).1⟩,B.get ⟨p.2,(bounds p hp).2⟩)) ?_ ?_ ?_
  · intro p hp
    obtain ⟨hi,hj,e⟩ := (mem p).mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem hi),
      List.mem_toFinset.mpr (List.getElem_mem hj)⟩,e⟩
  · intro p hp q hq e
    exact Prod.ext (pos_eq ha (congrArg Prod.fst e)) (pos_eq hb (congrArg Prod.snd e))
  · rintro ⟨x,y⟩ h
    obtain ⟨m,e⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp m
    obtain ⟨i,hi,ex⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hx)
    obtain ⟨j,hj,ey⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hy)
    refine ⟨(i,j),(mem _).mpr ⟨hi,hj,?_⟩,Prod.ext ex ey⟩
    exact (congrArg res ex).trans (e.trans (congrArg res ey).symm)

#print axioms count
end Uniform2752.JoinCount
