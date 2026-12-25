import Uniform2752TopKey

/-! The second pass through the HT3 child lists.
`loneP` and `pairsP` follow the usable-index filter and left-major order
of Alias29SrSpec. Here indices are bounded and equality is tested on
labels for the actual modulus, including 56. The entries examined before
the second pass also participate in the full-node count. -/

namespace Uniform2752.Top
open Finset ShrincsGolfCandidate.Match
set_option autoImplicit false

/-- All entries of a child, the positions it selected before filtering
twins, and the two input indices recorded at each position. -/
structure Batch (N : Type) where
  nodes : List N
  out : List (Fin nodes.length)
  source : Fin nodes.length → ℕ × ℕ

namespace Batch
variable {N R V γ : Type} [DecidableEq N] [DecidableEq R]

abbrev Pos (b : Batch N) := Fin b.nodes.length

def loneP (b : Batch N) : List b.Pos :=
  b.out.filter fun j => b.nodes.count (b.nodes.get j) == 1

def pairsP (label : N → R) (l r : Batch N) : List (l.Pos × r.Pos) :=
  l.loneP.flatMap fun i =>
    (r.loneP.filter fun j => label (l.nodes.get i) == label (r.nodes.get j)).map fun j => (i, j)

def clipped (label : N → R) (n : ℕ) (l r : Batch N) : List (ℕ × ℕ) :=
  ((pairsP label l r).take n).map fun p => (p.1.val, p.2.val)

/-- Every stored position has a distinct coordinate, including positions
outside `out`. Only selected positions contribute to the child set. -/
structure Placement (b : Batch N) (project : N → V) (h : γ → V) (I : Finset γ) where
  slot : b.Pos ↪ γ
  reads : ∀ i, project (b.nodes.get i) = h (slot i)
  selected : I = b.out.toFinset.map slot

variable {b l r : Batch N} {label : N → R} {project : N → V} {h : γ → V}
  {I J : Finset γ} [Fintype γ]

/-- Uniqueness of the projected word among all examined coordinates
implies that the whole node occurs exactly once in its own child. -/
theorem Placement.lone (p : Placement b project h I) {i : b.Pos}
    (out : i ∈ b.out) (unique : Uniq univ h (p.slot i)) : i ∈ b.loneP := by
  have test : ((fun n => n == b.nodes.get i) ∘ b.nodes.get) = (fun j => j == i) := by
    funext j
    apply Bool.eq_iff_iff.mpr
    simp only [Function.comp_apply, beq_iff_eq]
    constructor
    · intro eq
      by_contra ne
      exact unique _ (mem_univ _) (p.slot.injective.ne ne)
        ((p.reads j).symm.trans ((congrArg project eq).trans (p.reads i)))
    · rintro rfl; rfl
  refine List.mem_filter.mpr ⟨out, beq_iff_eq.mpr ?_⟩
  calc
    _ = ((List.finRange b.nodes.length).map b.nodes.get).count (b.nodes.get i) := by
      rw [List.map_get_finRange]
    _ = (List.finRange b.nodes.length).count i := by
      rw [List.count_eq_countP, List.countP_map, test, ← List.count_eq_countP]
    _ = 1 := List.count_eq_one_of_mem (List.nodup_finRange _) (by simp)

/-- Each counted pair lifts back to a pair of child positions in the
ordered scan. The converse can fail when distinct nodes project to
the same word. -/
theorem cntU_le_pairs [DecidableEq V] [DecidableEq γ] (res : V → R)
    (labels : ∀ a, label a = res (project a))
    (L : Placement l project h I) (R' : Placement r project h J) :
    cntU res univ I J h ≤ (pairsP label l r).length := by
  refine (card_le_card_of_surjOn (s := (pairsP label l r).toFinset)
    (fun p => (L.slot p.1, R'.slot p.2)) ?_).trans (List.toFinset_card_le _)
  rintro ⟨x, y⟩ xy
  obtain ⟨both, ux, uy, eq⟩ := mem_filter.mp xy
  rw [L.selected, R'.selected] at both
  obtain ⟨hx, hy⟩ := mem_product.mp both
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
  refine ⟨(i,j), List.mem_toFinset.mpr (List.mem_flatMap.mpr
    ⟨i, L.lone (List.mem_toFinset.mp hi) ux, List.mem_map.mpr
      ⟨j, List.mem_filter.mpr ⟨R'.lone (List.mem_toFinset.mp hj) uy, beq_iff_eq.mpr ?_⟩,
       rfl⟩⟩), rfl⟩
  rw [labels, labels, L.reads, R'.reads]
  exact eq

theorem nodup_clipped (label : N → R) (n : ℕ) (hl : l.out.Nodup) (hr : r.out.Nodup) :
    (clipped label n l r).Nodup := by
  have no : (pairsP label l r).Nodup := by
    refine List.nodup_flatMap.mpr ⟨fun i _ => ((hr.filter _).filter _).map
      (fun a b eq => congrArg Prod.snd eq), (hl.filter _).imp ?_⟩
    intro i j ne p hi hj
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hi
    obtain ⟨_, _, eq⟩ := List.mem_map.mp hj
    exact ne (congrArg Prod.fst eq).symm
  exact (no.sublist (List.take_sublist _ _)).map fun a b e =>
    Prod.ext (Fin.ext (congrArg Prod.fst e)) (Fin.ext (congrArg Prod.snd e))

end Batch

open Batch
variable {Ω N : Type} {i : Site} {x : Draw Ω i} {ω : Ω} {l r : Batch N}

/-- The exact field read for the position before reducing it modulo the
join modulus. -/
def Draw.field (x : Draw Ω i) (ω : Ω) (j : Fin x.k) : Fin x.N :=
  (x.split ω).2 (x.loc (x.split ω).1 j)

/-- Each child embeds its examined entries into the draw. These slots
must be distinct across children as well. Labels may be computed by
any implementation that agrees with reduction of the projected field. -/
structure Aligned (x : Draw Ω i) (ω : Ω) (label : N → Fin (spec i).modulus)
    (l r : Batch N) where
  project : N → Fin x.N
  labels : ∀ a, label a = residue (schedule i).1.1 (project a)
  left : Placement l project (x.field ω) (x.left (x.split ω).1)
  right : Placement r project (x.field ω) (x.right (x.split ω).1)
  apart : ∀ a b, left.slot a ≠ right.slot b

variable {label : N → Fin (spec i).modulus}

theorem Aligned.ready (h : Aligned x ω label l r) (hl : l.out.Nodup) (hr : r.out.Nodup)
    (nl : (spec i).child ≤ l.out.length) (nr : (spec i).child ≤ r.out.length) :
    x.ready ω := by
  simp only [Draw.ready, h.left.selected, h.right.selected, card_map,
    List.toFinset_card_of_nodup hl, List.toFinset_card_of_nodup hr]
  refine ⟨disjoint_left.mpr ?_, nl, nr⟩
  intro a ha hb
  obtain ⟨u, _, rfl⟩ := mem_map.mp ha
  obtain ⟨v, _, e⟩ := mem_map.mp hb
  exact h.apart u v e.symm

variable [DecidableEq N]

theorem Aligned.clipped_length (h : Aligned x ω label l r) :
    min (spec i).target (x.matchesKept ω) ≤ (clipped label (spec i).target l r).length := by
  rw [clipped, List.length_map, List.length_take]
  exact min_le_min le_rfl (cntU_le_pairs _ h.labels h.left h.right)

/-- Deterministic records of the second pass. At a non-root join, reading
the recorded input indices back in output order gives the clipped list.
Entries may have been reused from the first pass or appended. The root
only tests the first match, so it needs no stored output list. -/
structure Pass (labels : (i : Site) → N → Fin (spec i).modulus)
    (b : ℕ → Batch N) : Prop where
  leaves : ∀ j, 412 ≤ j → j < 824 →
    (b j).nodes.length = 5 ∧ (b j).out = List.finRange (b j).nodes.length
  records : ∀ i : Site, 0 < i.val →
    let j := i.val + 1
    (b j).out.map (b j).source =
      clipped (labels i) (spec i).target (b (2*j)) (b (2*j+1))

variable {labels : (i : Site) → N → Fin (spec i).modulus} {b : ℕ → Batch N}

/-- Distinct output indices follow from the recorded pairs, even if
the values stored at those indices are equal. -/
theorem Pass.nodup (p : Pass labels b) (j : ℕ) (lo : 2 ≤ j) (hi : j < 824) :
    (b j).out.Nodup := by
  by_cases tip : 412 ≤ j
  · rw [(p.leaves j tip hi).2]
    exact List.nodup_finRange _
  let i : Site := ⟨j-1, by omega⟩
  have idx : i.val + 1 = j := Nat.sub_add_cancel (by omega)
  have output := p.records i (by omega)
  dsimp only at output
  rw [idx] at output
  apply List.Nodup.of_map (b j).source
  rw [output]
  exact nodup_clipped _ _ (p.nodup (2*j) (by omega) (by omega))
    (p.nodup (2*j+1) (by omega) (by omega))
termination_by 824 - j

/-- A miss of the ordered scan discharges the delivery conditions of
`EmptyRoot`. The candidate must exhibit the placement and label facts at
joins whose two children were full. -/
theorem Pass.emptyRoot (p : Pass labels b) (draw : ∀ i : Site, Draw Ω i)
    (fits : ∀ i : Site,
      let j := i.val + 1
      (spec i).child ≤ (b (2*j)).out.length → (spec i).child ≤ (b (2*j+1)).out.length →
        Nonempty (Aligned (draw i) ω (labels i) (b (2*j)) (b (2*j+1))))
    (miss : (pairsP (labels 0) (b 2) (b 3)).head? = none) :
    EmptyRoot draw ω := by
  refine ⟨fun j => if j = 1 then 0 else (b j).out.length, if_pos rfl, ?_, ?_⟩
  · intro j lo hi
    obtain ⟨len, out⟩ := p.leaves j lo hi
    simp [show j ≠ 1 by omega, out, len]
  intro i
  let j := i.val + 1
  have jl : 2 ≤ 2*j := by omega
  have jr : 2*j+1 < 824 := by omega
  dsimp only
  rw [(schedule i).2.2.1, (schedule i).2.2.2, if_neg (by omega : 2*j ≠ 1),
    if_neg (by omega : 2*j+1 ≠ 1)]
  intro hl hr
  obtain ⟨aligned⟩ := fits i hl hr
  refine ⟨aligned.ready (p.nodup _ jl (by omega)) (p.nodup _ (by omega) jr) hl hr,
    aligned.clipped_length.trans ?_⟩
  by_cases root : i = 0
  · subst i
    change (clipped (labels 0) _ (b 2) (b 3)).length ≤ 0
    simp [clipped, List.head?_eq_none_iff.mp miss]
  · have pos : 0 < i.val := Nat.pos_of_ne_zero fun e => root (Fin.ext e)
    rw [if_neg (by omega : j ≠ 1)]
    exact le_of_eq (by rw [← p.records i pos, List.length_map])

#print axioms Placement.lone
#print axioms cntU_le_pairs
#print axioms nodup_clipped
#print axioms Aligned.ready
#print axioms Aligned.clipped_length
#print axioms Pass.nodup
#print axioms Pass.emptyRoot
end Uniform2752.Top
