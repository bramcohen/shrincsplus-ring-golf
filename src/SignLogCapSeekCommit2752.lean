import SignLogCapSeekEmitted2752

/-! The scan hit and its commit at a nonroot frame (docs/reduction/SignLogSeekInvariant2752.md,
"Suspension on finite arrays"): a hit at r appends orient(t,r) to `emitted`, and the
commit writes exactly that linked pair as the frame's next record, so `matchesAt` holds
at r+1 with the frame's count raised by one. Stated over tag and link equalities, so it
applies whatever else the commit writes. -/
namespace Alias29.U2752.LogHeads.Bucket.Site.S11
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Signer.Scan.Stores.OwnerOffer (Tree)
set_option autoImplicit false

variable {l : Tree} {s u : M} {n n' : Counts} {i t r : ℕ}

/-- Children tags equal on the inspected ranges keep the batch. -/
theorem batch_tags (hl : ∀ a < (t+2)/2, tag l u (2*i) a = tag l s (2*i) a)
    (hr : ∀ b < (t+1)/2, tag l u (2*i+1) b = tag l s (2*i+1) b) {T q : ℕ} (hT : T ≤ t)
    (hq : q ≤ widthAt T) : batch l u i T q = batch l s i T q := by
  unfold batch
  apply List.filter_congr
  intro x hx
  simp only [List.mem_map,List.mem_range] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  unfold orient agrees widthAt at *
  split
  · rw [hl _ (by omega),hr _ (by omega)]
  · rw [hl _ (by omega),hr _ (by omega)]

theorem emitted_tags (hl : ∀ a < (t+2)/2, tag l u (2*i) a = tag l s (2*i) a)
    (hr : ∀ b < (t+1)/2, tag l u (2*i+1) b = tag l s (2*i+1) b) (hq : r ≤ widthAt t) :
    emitted l u i t r = emitted l s i t r := by
  unfold emitted
  rw [batch_tags hl hr le_rfl hq]
  congr 1
  apply List.flatMap_congr
  intro a ha
  simp only [List.mem_range] at ha
  exact batch_tags hl hr (by omega) le_rfl

theorem agrees_tags (hl : ∀ a < (t+2)/2, tag l u (2*i) a = tag l s (2*i) a)
    (hr : ∀ b < (t+1)/2, tag l u (2*i+1) b = tag l s (2*i+1) b) (hq : r < widthAt t) :
    agrees l u i (orient t r) = agrees l s i (orient t r) := by
  unfold orient agrees widthAt at *
  split
  · rw [hl _ (by omega),hr _ (by omega)]
  · rw [hl _ (by omega),hr _ (by omega)]

/-- The commit after a hit. -/
theorem commit_matches (m : matchesAt l s n i t r) (rlt : r < widthAt t)
    (hit : agrees l s i (orient t r) = true)
    (hl : ∀ a < (t+2)/2, tag l u (2*i) a = tag l s (2*i) a)
    (hr : ∀ b < (t+1)/2, tag l u (2*i+1) b = tag l s (2*i+1) b)
    (old : ∀ j < n i, ∀ ab, linked l s i j ab → linked l u i j ab)
    (new : linked l u i (n i) (orient t r)) (count : n' i = n i + 1) :
    matchesAt l u n' i t (r+1) := by
  obtain ⟨len,links⟩ := m
  have e : emitted l u i t (r+1) = emitted l s i t r ++ [orient t r] := by
    rw [emitted_hit ((agrees_tags hl hr rlt).trans hit),emitted_tags hl hr (by omega)]
  refine ⟨?_,fun j ab hj => ?_⟩
  · show (emitted l u i t (r+1)).length = n' i
    rw [e,List.length_append,List.length_singleton,count]
    exact congrArg (· + 1) len
  · change (emitted l u i t (r+1))[j]? = some ab at hj
    rw [e] at hj
    by_cases lt : j < n i
    · rw [List.getElem?_append_left (by rw [len]; exact lt)] at hj
      exact old j lt ab (links j ab hj)
    · have jn : j = n i := by
        have := (List.getElem?_eq_some_iff.mp hj).1
        simp only [List.length_append,List.length_singleton] at this
        omega
      subst jn
      rw [List.getElem?_append_right (by rw [len]),len,Nat.sub_self] at hj
      simp only [List.getElem?_cons_zero,Option.some.injEq] at hj
      rw [← hj]
      exact new

/-- Before batch t starts only indices below the old counts are inspected: the left
child below (t+1)/2 and the right below t/2, so a child's append at its old count keeps
`emitted` at r = 0. -/
theorem emitted_tags0 (hl : ∀ a < (t+1)/2, tag l u (2*i) a = tag l s (2*i) a)
    (hr : ∀ b < t/2, tag l u (2*i+1) b = tag l s (2*i+1) b) :
    emitted l u i t 0 = emitted l s i t 0 := by
  unfold emitted
  simp only [batch,List.range_zero,List.map_nil,List.filter_nil,List.append_nil]
  apply List.flatMap_congr
  intro a ha
  simp only [List.mem_range] at ha
  apply List.filter_congr
  intro x hx
  simp only [List.mem_map,List.mem_range] at hx
  obtain ⟨y,hy,rfl⟩ := hx
  unfold orient agrees widthAt at *
  split
  · rw [hl _ (by omega),hr _ (by omega)]
  · rw [hl _ (by omega),hr _ (by omega)]

/-- A child's append keeps the parent's waiting matches. -/
theorem waiting_matches (m : matchesAt l s n i t 0)
    (hl : ∀ a < (t+1)/2, tag l u (2*i) a = tag l s (2*i) a)
    (hr : ∀ b < t/2, tag l u (2*i+1) b = tag l s (2*i+1) b)
    (old : ∀ j < n i, ∀ ab, linked l s i j ab → linked l u i j ab) (count : n' i = n i) :
    matchesAt l u n' i t 0 := by
  obtain ⟨len,links⟩ := m
  have e := emitted_tags0 hl hr (s := s) (u := u)
  refine ⟨?_,fun j ab hj => ?_⟩
  · show (emitted l u i t 0).length = n' i
    rw [e,count]; exact len
  · change (emitted l u i t 0)[j]? = some ab at hj
    rw [e] at hj
    have lt : j < n i := by
      have := (List.getElem?_eq_some_iff.mp hj).1
      rw [len] at this; exact this
    exact old j lt ab (links j ab hj)

#print axioms emitted_tags
#print axioms waiting_matches
#print axioms commit_matches
end Alias29.U2752.LogHeads.Bucket.Site.S11
