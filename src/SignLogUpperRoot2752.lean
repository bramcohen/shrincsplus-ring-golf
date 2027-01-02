import SignLogCapNondraw2752

namespace Uniform2752.GiveUp.LogRows.Orders.UpperModel
open Alias29.Shortage (Ans)
open Uniform2752.JoinTails (Fixed Site widths moduli)
open Uniform2752.CountScreen (data)
open Uniform2752.CapRowBounds (rowMod label120)
open ShrincsGolfCandidate.Match (cntS)
open scoped Classical
set_option autoImplicit false

set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

section
def lim (n d : ℕ) := if n ≤ d then 2 ^ (d - n) else 0

def Cover (k : Fin 3) (T n : ℕ) (E : (Fin T → Ans) → Prop) : Prop :=
  ∃ F : (d : Fin 8) → List (Fixed k d T),
    (∀ d, (F d).length ≤ lim n d.val) ∧
    ∀ ω, E ω → ∃ d, ∃ x ∈ F d, x.short (fun t => lowBits 120 (ω t))

variable {T n : ℕ} {k : Fin 3} {d : Fin 8} {E L R : (Fin T → Ans) → Prop}

theorem Cover.empty (h : ∀ ω, ¬ E ω) : Cover k T n E :=
  ⟨fun _ => [], fun _ => Nat.zero_le _, fun ω hE => False.elim (h ω hE)⟩

def singletonAt (x : Fixed k d T) (j : Fin 8) : List (Fixed k j T) :=
  if h : d = j then [h ▸ x] else []

theorem budget (x : Fixed k d T) (j : Fin 8) :
    (singletonAt x j).length + (lim (d.val + 1) j.val + lim (d.val + 1) j.val) ≤
      lim d.val j.val := by
  by_cases eq : d = j
  · subst j
    simp [singletonAt, lim, show ¬ d.val + 1 ≤ d.val by omega]
  rw [singletonAt, dif_neg eq, List.length_nil, Nat.zero_add]
  by_cases lt : j.val < d.val
  · simp [lim, Nat.not_le.mpr lt, show ¬d.val + 1 ≤ j.val by omega]
  have h : d.val + 1 ≤ j.val := by omega
  rw [lim, lim, if_pos h, if_pos (by omega : d.val ≤ j.val)]
  rw [show j.val - d.val = j.val - (d.val + 1) + 1 by omega, Nat.pow_succ, Nat.mul_two] <;> exact Nat.le_refl _

theorem Cover.node (x : Fixed k d T)
    (l : Cover k T (d.val + 1) L) (r : Cover k T (d.val + 1) R)
    (h : ∀ ω, E ω → x.short (fun t => lowBits 120 (ω t)) ∨ L ω ∨ R ω) :
    Cover k T d.val E := by
  obtain ⟨F, hf, lf⟩ := l
  obtain ⟨G, hg, rg⟩ := r
  refine ⟨fun j => singletonAt x j ++ (F j ++ G j), fun j => ?_, ?_⟩
  · rw [List.length_append, List.length_append]
    exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (hf j) (hg j)) _) (budget x j)
  intro ω hE
  rcases h ω hE with hx|hl|hr
  · exact ⟨d, x, List.mem_append.mpr (.inl (by simp [singletonAt])), hx⟩
  · obtain ⟨j, y, hy, hs⟩ := lf ω hl
    exact ⟨j, y, List.mem_append.mpr (.inr (List.mem_append.mpr (.inl hy))), hs⟩
  · obtain ⟨j, y, hy, hs⟩ := rg ω hr
    exact ⟨j, y, List.mem_append.mpr (.inr (List.mem_append.mpr (.inr hy))), hs⟩

theorem Cover.upper (h : Cover k T 0 E) : Upper k E := by
  obtain ⟨F, hf, cov⟩ := h
  let sites := Finset.univ.filter fun j : Site => j.2.val < (F j.1).length
  let x : (j : sites) → Fixed k j.val.1 T := fun j =>
    (F j.val.1)[j.val.2.val]'(Finset.mem_filter.mp j.property).2
  apply slot_upper k sites x
  intro ω hE
  obtain ⟨d, y, hy, hs⟩ := cov ω hE
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  have hpow : i < 2 ^ d.val := lt_of_lt_of_le hi (by simpa [lim] using hf d)
  exact ⟨⟨⟨d, i, hpow⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, hs⟩

def Tracked {Q V : Type} (k : Fin 3) (n : ℕ) (M : TreeModel Q V) : Prop :=
  ∀ {T : ℕ} (e : Fin M.T ↪ Fin T), Cover k T n (fun ω => M.oldShort (ω ∘ e))
end

variable {Q V : Type} {i : Fin 4}

theorem tracked_join [DecidableEq V] (k : Fin 3) (d : Fin 8)
    (agree : V → V → Bool) (cap : ℕ) (hc : (widths k).get d.castSucc ≤ cap)
    (l r : TreeModel Q V)
    (hl : (widths k).get d.succ ≤ l.oldCap) (hr : (widths k).get d.succ ≤ r.oldCap)
    (ha : ∀ a b : Ans, agree (l.outDec a) (r.outDec b) =
      decide ((lowBits 120 a).val % (moduli k).get d = (lowBits 120 b).val % (moduli k).get d))
    (sep : Disjoint l.region r.region) (pkt : V × V ↪ Q)
    (away : Disjoint (l.region ∪ r.region) (Set.range pkt)) (dec : Ans → V)
    (low : ∀ a b : Ans, dec a = dec b → lowBits 119 a = lowBits 119 b)
    (L : Tracked k (d.val + 1) l) (R : Tracked k (d.val + 1) r) :
    Tracked k d.val (TreeModel.joinNode agree ((widths k).get d.castSucc) cap hc
      l r sep pkt away dec low) := by
  intro T e
  let p := (embAddLeft (l.T + r.T) cap).trans e
  refine Cover.node (TreeModel.joinNodeFixedSite k d l r cap hl hr e)
    (L ((embAddLeft l.T r.T).trans p)) (R ((embAddRight l.T r.T).trans p)) ?_
  intro ω h
  rcases h with ⟨xs, ys, hx, hy, hlt⟩|rest
  · exact Or.inl (TreeModel.joinNode_fixed_short k d agree cap hc l r hl hr ha e ω xs ys hx hy hlt)
  · exact Or.inr rest

theorem constants (k : Fin 3) (hi : i.val = k.val + 1) :
    oldWidth i.val = (widths k).get (0 : Fin 8).succ ∧
    rowMod i.val = (moduli k).get 0 ∧
    (data i.val).offers = (widths k).get (0 : Fin 8).castSucc := by
  rw [hi]
  clear hi
  revert k
  decide +kernel

theorem root_upper (k : Fin 3) (hi : i.val = k.val + 1)
    (M : RootModel Q V i) (L : Tracked k 1 M.left) (R : Tracked k 1 M.right) :
    Upper k M.rootOldShortSlot := by
  obtain ⟨hw, hm, ho⟩ := constants k hi
  let top : Fixed k 0 M.T :=
    ⟨Finset.univ.map M.oldLeftSlots, Finset.univ.map M.oldRightSlots,
      M.oldSlots_disjoint, by simpa using hw, by simpa using hw⟩
  apply Cover.upper
  refine Cover.node top (L M.eL) (R M.eR) ?_
  intro ω h
  rcases h with ⟨xs, ys, hL, hR, hlt⟩|rest
  · left
    have hxs : oldWidth i.val ≤ xs.length :=
      M.left_old ▸ (M.left.slot_spec _ xs hL).2.1
    have hys : oldWidth i.val ≤ ys.length :=
      M.right_old ▸ (M.right.slot_spec _ ys hR).2.1
    let proj := fun a : Ans => (lowBits 120 a).val % (moduli k).get 0
    have ha : ∀ a b : Ans, rootAgree i (M.toLabel (M.left.outDec a))
        (M.toLabel (M.right.outDec b)) = decide (proj a = proj b) := by
      intro a b
      unfold rootAgree
      rw [M.label_mod_left a, M.label_mod_right b, hm]
      rfl
    have eq := disc_length_eq_cntS (rootAgree i) proj
      (fun a => M.toLabel (M.left.outDec a)) (fun b => M.toLabel (M.right.outDec b))
      ha M.oldLeftSlots M.oldRightSlots ω (xs.map M.toLabel) (ys.map M.toLabel)
      (by simpa using hxs) (by simpa using hys)
      (fun j hj => by
        rw [List.getElem_map, M.left.slot_entry _ xs j (lt_of_lt_of_le hj hxs) hL]; rfl)
      (fun j hj => by
        rw [List.getElem_map, M.right.slot_entry _ ys j (lt_of_lt_of_le hj hys) hR]; rfl)
    rw [eq, ho] at hlt
    simpa only [Fixed.short, top, cntS, proj] using hlt
  · exact Or.inr rest

theorem side_pairs (M : TreeModel Q V) (h : M.T ≤ 65536) :
    M.repPairs.card ≤ 65536 * 65536 := by
  refine (Finset.card_le_univ _).trans ?_
  rw [Fintype.card_prod, Fintype.card_fin]
  exact Nat.mul_le_mul h h

theorem repeat_bound (M : RootModel Q V i) (l : M.left.T ≤ 65536) (r : M.right.T ≤ 65536) :
    M.allRepPairs.card ≤ 2 ^ 33 := by
  refine (Finset.card_union_le _ _).trans ?_
  exact (Nat.add_le_add ((mapPairs_card_le M.eL _).trans (side_pairs M.left l))
    ((mapPairs_card_le M.eR _).trans (side_pairs M.right r))).trans (by decide +kernel)

end Uniform2752.GiveUp.LogRows.Orders.UpperModel
