import Uniform2754HighSourceOrderedEventVrecVT
import Uniform2754HighSourceOrderedEventNoChain
/-!
The block class of the cut V-first recursion (rabatelr-1, CH47; rulings 1008Z and 1027Z).  NOT BUILT here (imports
VrecVT, about 6,100 modules); replay on Bram's Mac.  Checked against the verbatim mock of `setrecVT` plus the built
`NoChain` (std axioms).  No `sorry`.  Additive.

Block `m` starts at the path site `x0` at date `a0 = 4m`.  Its roots at dates `a0 + 1 .. a0 + 4` are siblings of the
path, so children of earlier path sites, and every node of the recursion at date `t` descends from `x0` at depth
`t - a0`.

* `PinOK x0 a0 t κ` : `κ = vis t1 w`, `a0 <= t1 < t`, `w` an outside parent of a block node at `t1`.
* `BlockCls k x0 a0 Hin t Y H` : `Y` descends from `x0` at depth `t - a0`, and `H i = Hin i` and the pins `P i`.
* `pin_blocks` : a pinned helper holds no leaf cell at `t <= a0 + 9` (`no_chain_tapes`).
* `block_hone`, `block_hcls` : the two hypotheses of `setrecVT` for this class.  `hone` needs only the incoming
  one-cell rate `hin` (for an unpinned helper); a pinned helper's term is zero.
* `setrecV_block` : `setrecVT` for `T <= a0 + 10`, `T <= 46`.  Open inputs: `hin` and the frontier `hbase`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

attribute [local instance] cellDecEq

/-- A helper's position tape, as `Tapes` over one helper. -/
def pathTapes (P : Contacts.Path) : Tapes Unit := ⟨fun _ => P.site, fun _ => P.dir, fun _ => P.follows⟩

/-- A pin of the block class at the level `t`: the leaf cell `vis t1 w`, `a0 <= t1 < t`, with `w` an outside parent
of a block node at `t1` (a descendant of `x0` at depth `t1 - a0`). -/
def PinOK (x0 : Site) (a0 t : ℕ) : Contacts.Cell → Prop
  | .vis t1 w => a0 ≤ t1 ∧ t1 < t ∧ ∃ z, DescZ x0 (t1 - a0) z ∧ w ≠ z ∧ ∃ b b' : Bool, step w b = step z b'
  | .sent _ _ => False

/-- The class of the block recursion at the level `t`: the open set `Y` descends from `x0` at depth `t - a0`, and
each helper `i` is the incoming `Hin i` together with the pins `P i`. -/
def BlockCls (k : Fin 3) {q : ℕ} (x0 : Site) (a0 : ℕ) (Hin : Fin q → Ticket → Prop)
    (t : ℕ) (Y : Finset Site) (H : Fin q → Ticket → Prop) : Prop :=
  a0 ≤ t ∧ (∀ y ∈ Y, DescZ x0 (t - a0) y) ∧
    ∃ P : Fin q → Finset Contacts.Cell, (∀ i, ∀ κ ∈ P i, PinOK x0 a0 t κ) ∧
      H = fun i y => Hin i y ∧ ∀ κ ∈ P i, heldBy k y κ

/-- A pinned helper does not hold a leaf cell `vis t v` (`v` an outside parent of a block node at `t`) while
`t <= a0 + 9`: `no_chain_tapes`. -/
theorem pin_blocks (k : Fin 3) (y : Ticket) {x0 : Site} {a0 t : ℕ} (ht : t ≤ a0 + 9)
    {κ : Contacts.Cell} (hκ : PinOK x0 a0 t κ) (hy : heldBy k y κ)
    {z2 v : Site} (hz2 : DescZ x0 (t - a0) z2) (hvne : v ≠ z2) {c c' : Bool}
    (hvz : step v c = step z2 c') :
    ¬ heldBy k y (Contacts.Cell.vis t v) := by
  cases κ with
  | sent _ _ => exact hκ.elim
  | vis t1 w =>
    obtain ⟨ha, hlt, z, hz, hwne, b, b', hwz⟩ := hκ
    intro hv
    have hg : 1 ≤ t - t1 := by omega
    have e : t1 + (t - t1) = t := by omega
    have hz2' : DescZ x0 (t1 + (t - t1) - a0) z2 := by rw [e]; exact hz2
    refine no_chain_tapes (pathTapes (Event.path k y)) () hg ha (by omega) hz hz2' hwz hwne hvz hvne hy ?_
    show (Event.path k y).site (t1 + (t - t1)) = v
    rw [e]
    exact hv

theorem outPar_block {x0 : Site} {a0 t : ℕ} {Z A : Finset Site} (hZ : ∀ z ∈ Z, DescZ x0 (t - a0) z)
    (hA : A ⊆ kids Z) {v : Site} (hv : v ∈ outPar Z A) :
    ∃ z2, DescZ x0 (t - a0) z2 ∧ v ≠ z2 ∧ ∃ b b' : Bool, step v b = step z2 b' := by
  obtain ⟨-, hvZ, c, hcA, bw, hwc⟩ := Finset.mem_filter.mp hv
  obtain ⟨z2, hz2, b2, hzc⟩ := (mem_kids _ c).mp (hA hcA)
  exact ⟨z2, hZ z2 hz2, fun e => hvZ (e ▸ hz2), bw, b2, hwc.trans hzc.symm⟩

/-- `hone` for the block class below `a0 + 10`: an unpinned helper is priced by the incoming rate `hin`, a pinned one
holds no further leaf cell. -/
theorem block_hone (k : Fin 3) {q : ℕ} (x0 : Site) (a0 : ℕ) (Hin : Fin q → Ticket → Prop)
    (roots : ℕ → Finset Site) (hroots : ∀ t, a0 ≤ t → ∀ x ∈ roots t, DescZ x0 (t - a0) x)
    (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t)
    (hin : ∀ t (i : Fin q) (v : Site), a0 ≤ t → t ≤ a0 + 9 →
      (∃ z, DescZ x0 (t - a0) z ∧ ∃ b b' : Bool, step v b = step z b') →
      probability (fun y => Hin i y ∧ heldBy k y (Contacts.Cell.vis t v)) ≤ probability (Hin i) * r t) :
    ∀ t Y H, t ≤ a0 + 9 → BlockCls k x0 a0 Hin t Y H → ∀ (i : Fin q) (A : Finset Site),
      A ⊆ kids (Y ∪ roots t) → ∀ v ∈ outPar (Y ∪ roots t) A,
        probability (fun y => H i y ∧ heldBy k y (Contacts.Cell.vis t v)) ≤ probability (H i) * r t := by
  rintro t Y H ht ⟨ha, hY, P, hP, rfl⟩ i A hA v hv
  have hZ : ∀ z ∈ Y ∪ roots t, DescZ x0 (t - a0) z := fun z hz =>
    (Finset.mem_union.mp hz).elim (hY z) (hroots t ha z)
  obtain ⟨z2, hd, hvne, bw, b2, hvz⟩ := outPar_block hZ hA hv
  beta_reduce
  by_cases hPi : P i = ∅
  · have e1 : (fun y => (Hin i y ∧ ∀ κ ∈ P i, heldBy k y κ) ∧ heldBy k y (Contacts.Cell.vis t v)) =
        fun y => Hin i y ∧ heldBy k y (Contacts.Cell.vis t v) := by
      funext y; simp [hPi]
    have e2 : (fun y => Hin i y ∧ ∀ κ ∈ P i, heldBy k y κ) = Hin i := by
      funext y; simp [hPi]
    rw [e1, e2]
    exact hin t i v ha ht ⟨z2, hd, bw, b2, hvz⟩
  · obtain ⟨κ, hκ⟩ := Finset.nonempty_iff_ne_empty.mpr hPi
    have h0 : probability (fun y => (Hin i y ∧ ∀ κ ∈ P i, heldBy k y κ) ∧ heldBy k y (Contacts.Cell.vis t v)) = 0 :=
      prob_zero _ fun y hy => pin_blocks k y ht (hP i κ hκ) (hy.1.2 κ hκ) hd hvne hvz hy.2
    rw [h0]
    exact mul_nonneg (probNN _) (hr t)

/-- `hcls` for the block class: the cells pinned at the level `t` join the pins. -/
theorem block_hcls (k : Fin 3) {q : ℕ} (x0 : Site) (a0 : ℕ) (Hin : Fin q → Ticket → Prop)
    (roots : ℕ → Finset Site) (hroots : ∀ t, a0 ≤ t → ∀ x ∈ roots t, DescZ x0 (t - a0) x) :
    ∀ t Y H, BlockCls k x0 a0 Hin t Y H → ∀ A, A ⊆ kids (Y ∪ roots t) →
      ∀ f : ((outPar (Y ∪ roots t) A).image (Contacts.Cell.vis t)) → Fin q,
        BlockCls k x0 a0 Hin (t + 1) (kids (Y ∪ roots t) \ A) (fun i y => H i y ∧
          ∀ κ : ((outPar (Y ∪ roots t) A).image (Contacts.Cell.vis t)), f κ = i → heldBy k y κ.1) := by
  rintro t Y H ⟨ha, hY, P, hP, rfl⟩ A hA f
  have hZ : ∀ z ∈ Y ∪ roots t, DescZ x0 (t - a0) z := fun z hz =>
    (Finset.mem_union.mp hz).elim (hY z) (hroots t ha z)
  refine ⟨by omega, ?_, fun i => P i ∪ (Finset.univ.filter (fun κ => f κ = i)).image Subtype.val, ?_, ?_⟩
  · intro c hc
    obtain ⟨z, hz, b, rfl⟩ := (mem_kids _ c).mp (Finset.mem_sdiff.mp hc).1
    have e : t + 1 - a0 = (t - a0) + 1 := by omega
    rw [e]
    exact descZ_step (hZ z hz) b
  · intro i κ hκ
    rcases Finset.mem_union.mp hκ with h | h
    · have h' := hP i κ h
      cases κ with
      | sent _ _ => exact h'.elim
      | vis t1 w => exact ⟨h'.1, by have := h'.2.1; omega, h'.2.2⟩
    · obtain ⟨κ', -, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨v, hv, hκv⟩ := Finset.mem_image.mp κ'.2
      rw [← hκv]
      obtain ⟨z2, hd, hvne, bw, b2, hvz⟩ := outPar_block hZ hA hv
      exact ⟨ha, Nat.lt_succ_self t, z2, hd, hvne, bw, b2, hvz⟩
  · funext i y
    apply propext
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun κ hκ => ?_⟩
      rcases hκ with h | ⟨κ', hf, rfl⟩
      · exact h2 κ h
      · exact h3 κ' hf
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun κ h => h2 κ (Or.inl h)⟩, fun κ' hf => h2 κ'.1 (Or.inr ⟨κ', hf, rfl⟩)⟩

/-- The incoming class starts the block recursion, with no pins. -/
theorem blockCls_start (k : Fin 3) {q : ℕ} (x0 : Site) (a0 : ℕ) (Hin : Fin q → Ticket → Prop)
    (t0 : ℕ) (ht0 : a0 ≤ t0) (Y0 : Finset Site) (hY0 : ∀ y ∈ Y0, DescZ x0 (t0 - a0) y) :
    BlockCls k x0 a0 Hin t0 Y0 Hin := by
  refine ⟨ht0, hY0, fun _ => ∅, fun _ κ h => absurd h (Finset.notMem_empty κ), ?_⟩
  funext i y
  simp

/-- The block recursion cut at `T <= a0 + 10`: `setrecVT` with the block class, `hone` and `hcls` discharged by
`block_hone` and `block_hcls`.  Left as hypotheses: the incoming one-cell rate `hin` and the frontier `hbase`. -/
theorem setrecV_block (k : Fin 3) {q : ℕ} (x0 : Site) (a0 : ℕ) (Hin : Fin q → Ticket → Prop)
    (roots : ℕ → Finset Site) (hroots : ∀ t, a0 ≤ t → ∀ x ∈ roots t, DescZ x0 (t - a0) x)
    (r : ℕ → ℚ) (hr : ∀ t, 0 ≤ r t)
    (hin : ∀ t (i : Fin q) (v : Site), a0 ≤ t → t ≤ a0 + 9 →
      (∃ z, DescZ x0 (t - a0) z ∧ ∃ b b' : Bool, step v b = step z b') →
      probability (fun y => Hin i y ∧ heldBy k y (Contacts.Cell.vis t v)) ≤ probability (Hin i) * r t)
    (T : ℕ) (hT : T ≤ 46) (hTa : T ≤ a0 + 10)
    (W : Finset Site → ℚ) (hW : ∀ Y, 0 ≤ W Y)
    (hbase : ∀ Y, BoxIH (BlockCls k x0 a0 Hin T Y) (fun b : Bucket q =>
        (∀ x ∈ Y ∪ roots T, OpenJ k b (46 - T) T x) ∧ FutV k roots b (T + 1)) (fun _ => W Y)) :
    ∀ (n t : ℕ) (Y : Finset Site), t + n = T →
      BoxIH (BlockCls k x0 a0 Hin t Y) (fun b : Bucket q =>
          (∀ x ∈ Y ∪ roots t, OpenJ k b (46 - t) t x) ∧ FutV k roots b (t + 1))
        (fun _ => VrecVT (q : ℚ) r roots W n t Y) :=
  setrecVT k r hr roots T hT (BlockCls k x0 a0 Hin) W hW hbase
    (fun t Y H _ hH => block_hcls k x0 a0 Hin roots hroots t Y H hH)
    (fun t Y H htT hH => block_hone k x0 a0 Hin roots hroots r hr hin t Y H (by omega) hH)

#print axioms setrecV_block

end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
