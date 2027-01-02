import ReaderJointReset2752
import ReaderPhysicalExit2752
import ReaderOwnerLayout2752
import ReaderMeasureOwner2752
import ReaderPMQuarter2752
import Uniform2752ReaderCarryLog

/-! Focused owner preparation and unconditional `Reader.fo` (`1.1.1.8.8.1–4`).
See Carbon3ReaderRisks23.md §1.2 and §3.1 Steps 2.2–2.4. -/
noncomputable section
namespace Uniform2752.Reader.FocusedOwner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)

open Alias29.U2752 (legacy2752)
open Alias29.U2752.Signer.Scan
open Alias29.U2752.Signer.Scan.Stores.Owner (Height)
open Alias29.U2752.Signer.Scan.Stores.Owner.LogRows.Installed (normPrepared normReserve)
open Alias29.U2752.SignerLog.Scan.TargetStages.Isolated
  (zeroInputs PostSeek focusedEntry focusedEntry_spec)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix ownerStop)
open Alias29.U2752.LogCap.OwnerPass (Prepared Wins)
open Alias29.U2752.InstalledRows (response)
open Alias29.U2752.MaskClasses (row2752)
open Alias29.U2752.OfferClass (packet word0_toNat)
open Attached.Route (height)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.Reuse.Mask (layoutDeep OwnerFacts)
open Uniform2752.Reuse.Mask.LogRows (Calls Uo₀ ownerCarry ownerCarry_hi nb_install)
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer)
open Uniform2752.GiveUp.LogRows (Header digit upperDigits drawSplit header payload)
open Uniform2752.GiveUp.LogRows.Orders (TreeModel RootModel coupleEquiv coupleEquiv_fresh ownerOfOrders)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel
  (Atom Inputs Basis Ports ownerKit model model_short position
   lhs rhs Named Seven PairSite quarterAt halfAt tipAt OwnerLayer)
open Uniform2752.GiveUp.LogRows.Orders.OwnerModel.OwnerLayer (Access fixedPorts fixedModel)
open Uniform2752.Reader.Prep.Measure.Owner (zeroExit TreeExit at_return)
open Uniform2752.Reader.PM (Zeros Nonces packets siteIndex)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical
  (isQuarter packed owners ring_inj)

open ShrincsGolfCandidate.S2795.Wire (query_word unpackWord)
open scoped Classical
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 600

/-! ### 1. Region congruence (`TreeModel.evalPhys_region`) -/

theorem TreeModel.evalPhys_region {Q V : Type} [DecidableEq Q] (T : TreeModel Q V)
    (z y : Q → Ans) (same : ∀ q ∈ T.region, z q = y q) :
    T.evalPhys z = T.evalPhys y := by
  let ω := (coupleEquiv T.causal (z, fun _ => (0 : Ans))).2
  have h1 : T.evalPhys z = T.evalSlot ω :=
    T.coupled_eq z ω (coupleEquiv_fresh T.causal z (fun _ => (0 : Ans)))
  have h2 : T.evalPhys y = T.evalSlot ω :=
    T.coupled_eq y ω fun t q hfr => by
      rw [coupleEquiv_fresh T.causal z (fun _ => (0 : Ans)) t q hfr]
      exact same q (T.in_region t ω q hfr.1)
  exact h1.trans h2.symm

/-! ### 2. Focus predicate `E`, `focus`, and `focusedCalls` -/

def zeroMenu (p : Place) : Zeros p := fun _ => (0, 0)

def E (p : Place) (q : Query) : Prop :=
  (¬ ∃ r : _root_.Uniform2754.Calls.Wire.Ring, isQuarter r ∧ ringQuery r = q) ∨
  (∃ j : Nonces p, ringQuery (packets p (zeroMenu p) j) = q)

def focus {D : Finset Query} (E : Place → Query → Prop) (p : Place)
    (v : Uniform2752.Reader.Prep.Measure.Owner.Row D p) :
    Uniform2752.Reader.Prep.Measure.Owner.Row D p := fun j =>
  if E p ((layoutDeep D).leaf.block p j).val then v j else 0

def focusedCalls {D : Finset Query} (C : Calls D) (E : Place → Query → Prop)
    (entry : Place → Fin (newCT 0) → MachineState) : Calls D :=
  { C with ownerExitOne := fun p c v =>
      Uniform2752.Reader.Prep.Measure.Owner.first zeroExit
        (Uniform2752.Reader.Prep.Measure.Owner.extend p (focus E p v)) (entry p c) }

/-! ### 3. Port & header inclusion in `E p` (`focused_port_in_E`, `focused_draw_in_E`) -/

private def FocusedAtom (n : ℕ) : Atom → Prop
  | .ring r site deg _ x y => r.val = 1 → deg.val = 7 → site.val < n ∧ x = 0 ∧ y = 0
  | .tip .. => True
  | .merge .. => True

private theorem finish_focused {A : Type} {i n r lim : ℕ}
    (row : Fin 2) (site : Fin 256)
    (base : (if row.val = 1 then site.val else 2 * site.val) = i)
    (rank : (if row.val = 1 then 0 else 8) = r)
    (a : Named A i n r) (pos : 0 < n)
    (ha : ∀ x, FocusedAtom lim (a.run x)) :
    ∀ x, FocusedAtom lim ((Named.finish row site base rank a pos).run x) := by
  intro x
  unfold Named.finish at x ⊢
  rcases x with (((((((x | _) | _) | _) | _) | _) | _) | _)
  · exact ha x
  all_goals
    intro _ hd
    exact absurd hd (by decide)

private theorem quarterAt_focused {lim : ℕ} (j : Fin 256) (hj : j.val < lim) :
    ∀ x, FocusedAtom lim ((quarterAt zeroInputs j).run x) := by
  apply finish_focused
  intro k _ _
  exact ⟨hj, rfl, rfl⟩

private theorem halfAt_focused {lim : ℕ} (j : ℕ) (lt : j < 128) (hj : 2 * j + 1 < lim) :
    ∀ x, FocusedAtom lim ((halfAt zeroInputs j lt).run x) := by
  apply finish_focused
  rintro ((x | y) | _)
  · exact quarterAt_focused ⟨2 * j, by omega⟩ (by dsimp; omega) x
  · exact quarterAt_focused ⟨2 * j + 1, by omega⟩ (by dsimp; omega) y
  · intro hr _
    exact absurd hr (by decide)

private theorem tipAt_focused {lim : ℕ} (j : ℕ) (lt : j < 64) (hj : 4 * j + 3 < lim) :
    ∀ x, FocusedAtom lim ((tipAt zeroInputs j lt).run x) := by
  rintro ((x | y) | _)
  · exact halfAt_focused (2 * j) (by omega) (by omega) x
  · exact halfAt_focused (2 * j + 1) (by omega) (by omega) y
  · trivial

private theorem leaves_focused (w : Uniform2754.Calls.Width) (H : ℕ) (small : H ≤ 6)
    (j : ℕ) (hj : j < 2 ^ H) :
    ∀ x, FocusedAtom (4 * 2 ^ H) (((OwnerLayer.leaves zeroInputs w H small).name j hj).run x) := by
  intro x
  exact tipAt_focused j (by have := Nat.pow_le_pow_right (n := 2) (by decide) small; omega)
    (by omega) x

private theorem step_focused {d k lim : ℕ} (X : OwnerLayer (d + 1) k)
    (dk : d ≤ 5) (kk : k < 5) (b : ℕ) (bits : b ≤ 120) (old cap : ℕ) (le : old ≤ cap)
    (hX : ∀ j (hj : j < 2 ^ (d + 1)), ∀ x, FocusedAtom lim ((X.name j hj).run x))
    (j : ℕ) (hj : j < 2 ^ d) :
    ∀ x, FocusedAtom lim (((X.step dk kk b bits old cap le).name j hj).run x) := by
  rintro ((x | y) | _)
  · exact hX (2 * j) (by rw [Nat.pow_succ]; omega) x
  · exact hX (2 * j + 1) (by rw [Nat.pow_succ]; omega) y
  · trivial

private theorem ports_focused {k lim : ℕ} (X : OwnerLayer 1 k)
    (hX : ∀ j (hj : j < 2 ^ 1), ∀ x, FocusedAtom lim ((X.name j hj).run x)) :
    ∀ i, FocusedAtom lim (X.ports i) := by
  rintro (x | y)
  · exact hX 0 (by decide) x
  · exact hX 1 (by decide) y

private theorem fixedPorts_focused (h : Height) :
    ∀ i : Ports h.count, FocusedAtom (4 * h.count) (fixedPorts zeroInputs h i) := by
  cases h
  · apply ports_focused
    repeat' apply step_focused
    exact leaves_focused _ _ _
  · apply ports_focused
    repeat' apply step_focused
    exact leaves_focused _ _ _
  · apply ports_focused
    repeat' apply step_focused
    exact leaves_focused _ _ _

private theorem position_eq_packed (p : Place) : position p = packed p := by
  apply Fin.ext
  change Alias29.U2752.SignerLog.Keys.pos p = _
  unfold Alias29.U2752.SignerLog.Keys.pos packed
  dsimp only
  omega

private theorem height_count_eq_owners (p : Place) : (height p).count = owners p := by
  unfold height owners
  by_cases h1 : p.2.1.val < 960 <;> by_cases h2 : p.2.2.2.val < 312
  · simp [h1, h2, Nat.not_le.mpr h1, Nat.not_le.mpr h2, Height.count]
  · simp [h1, h2, Nat.not_le.mpr h1, Nat.le_of_not_lt h2, Height.count]
  · simp [h1, h2, Nat.le_of_not_lt h1, Nat.not_le.mpr h2, Height.count]
  · simp [h1, h2, Nat.le_of_not_lt h1, Nat.le_of_not_lt h2, Height.count]

private theorem height_count_cases (p : Place) :
    (height p).count = 16 ∨ (height p).count = 32 ∨ (height p).count = 64 := by
  cases height p <;> simp [Height.count]

private theorem atom_ring_eq (p : Place) (r : Fin 2) (site : Fin 256) (deg : Fin 8)
    (nonce : Fin 5) (x y : Uniform2752.GiveUp.LogRows.Orders.OwnerModel.Endpoint) :
    (Atom.ring r site deg nonce x y).query p =
      ringQuery ⟨_root_.Uniform2754.Calls.Wire.widen (packed p), r, site, deg, nonce, x, y⟩ := by
  unfold Atom.query ringQuery
  rw [Atom.code, position_eq_packed]

theorem focused_port_in_E (p : Place) (i : Ports (height p).count) :
    E p ((fixedPorts zeroInputs (height p) i).query p) := by
  have hf := fixedPorts_focused (height p) i
  generalize ha : fixedPorts zeroInputs (height p) i = a at hf ⊢
  cases a with
  | tip o x y =>
    left
    rintro ⟨r, _, hr⟩
    have eq := congrArg (fun q : Query => q.2.toNat) hr
    rw [Atom.read, Atom.code] at eq
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound] at eq
    exact _root_.Uniform2754.Calls.Wire.separate r ⟨_root_.Uniform2754.Calls.Wire.widen (position p), o, x, y⟩ eq
  | merge h j x y =>
    left
    rintro ⟨r, _, hr⟩
    have eq := congrArg (fun q : Query => q.2.toNat) hr
    rw [Atom.read, Atom.code] at eq
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound] at eq
    exact _root_.Uniform2754.Calls.Wire.upper_ring (position p) (.merge h j) _ _ r eq.symm
  | ring r site deg nonce x y =>
    by_cases hq : r.val = 1 ∧ deg.val = 7
    · right
      obtain ⟨hsite, hx, hy⟩ := hf hq.1 hq.2
      rw [height_count_eq_owners] at hsite
      refine ⟨(⟨site.val, hsite⟩, nonce), ?_⟩
      rw [atom_ring_eq]
      apply congrArg ringQuery
      have hr1 : r = 1 := Fin.ext hq.1
      have hd7 : deg = 7 := Fin.ext hq.2
      subst hr1; subst hd7; subst hx; subst hy
      rfl
    · left
      rintro ⟨r', hr', heq⟩
      rw [atom_ring_eq] at heq
      have hrr := ring_inj heq
      subst hrr
      exact hq ⟨hr'.2.1, hr'.2.2⟩

theorem focused_draw_in_E {D : Finset Query} {p : Place}
    (hdr : Header D 0 p (digit p 0) (upperDigits p 0))
    (j : Uniform2752.GiveUp.LogRows.Orders.Index) :
    E p (hdr.draw j).val.val := by
  left
  rintro ⟨r, _, hr⟩
  have h1 : (ringQuery r).2.toNat % 256 = 231 := by
    simp only [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound]
    exact Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.ring_low r
  have h2 : ((hdr.draw j).val.val).2.toNat % 256 = 4 := by
    change (packet 0 (digit p 0) (upperDigits p 0) (payload j)).2.toNat % 256 = 4
    have hq := congrArg BitVec.toNat
      (query_word 1 (by decide)
        (Alias29.U2752.OfferClass.words 0 (digit p 0) (upperDigits p 0) (payload j)) (by decide))
    have hw0 := word0_toNat (l := 0) (leaf := digit p 0) (by decide) hdr.leaf
      (upperDigits p 0) (payload j)
    have hu : (unpackWord (packet 0 (digit p 0) (upperDigits p 0) (payload j)).2 0).toNat =
        digit p 0 * 4096 + (4 + 256 * 0) := by
      change (unpackWord (ShrincsGolfCandidate.S2795.Wire.mkQuery 1
        (Alias29.U2752.OfferClass.words 0 (digit p 0) (upperDigits p 0) (payload j))).2 0).toNat = _
      exact hq.trans hw0
    simp only [unpackWord, BitVec.extractLsb'_toNat, Nat.mul_zero, Nat.shiftRight_zero] at hu
    have hmod : (packet 0 (digit p 0) (upperDigits p 0) (payload j)).2.toNat % 256 =
        ((packet 0 (digit p 0) (upperDigits p 0) (payload j)).2.toNat % 2 ^ 64) % 256 := by
      omega
    rw [hmod, hu]
    omega
  rw [hr] at h1
  omega

/-! ### 4. Port-focused `synthetic_prepared` and `first_of_prepared` -/

theorem synthetic_prepared {Q : Type} [DecidableEq Q]
    {input : ShrincsGolf.Input legacy2752.sizes .sign}
    {p : Place} {c : Fin (newCT 0)} {b : MachineState} {g : Hash}
    (post : PostSeek input p c b)
    (e : Atom ↪ Q) (z : Q → Ans)
    (read : ∀ i : Ports (height p).count,
      let atom := fixedPorts zeroInputs (height p) i
      g (atom.query p) = z (e atom)) :
    let M := fixedModel (height p) zeroInputs e
    (M.rootOf z).Good 0 → ¬ M.ovfOf z →
    Prepared g c (Alias29.U2752.SignerLog.Scan.OfferWire.answer g p 0)
      ((M.rootOf z).order 0) b := by
  intro M good ok
  obtain ⟨a, S, seek, data, carry, pos, loads, high, credit, ctx⟩ := post
  let y : Q → Ans := fun q =>
    if hq : ∃ atom : Atom, e atom = q then g (hq.choose.query p) else z q
  have hy_atom : ∀ atom : Atom, y (e atom) = g (atom.query p) := by
    intro atom
    have hq : ∃ atom' : Atom, e atom' = e atom := ⟨atom, rfl⟩
    simp only [y, dif_pos hq, e.injective hq.choose_spec]
  have hy_port : ∀ i : Ports (height p).count,
      y (e (fixedPorts zeroInputs (height p) i)) =
      z (e (fixedPorts zeroInputs (height p) i)) := fun i =>
    (hy_atom _).trans (read i)
  let emb := (fixedPorts zeroInputs (height p)).trans e
  have hL : M.left.evalPhys y = M.left.evalPhys z := by
    apply TreeModel.evalPhys_region
    intro q hq
    have hmem : q ∈ Set.range (lhs emb) :=
      ((ownerKit (height p).count).build (lhs emb)).inside hq
    obtain ⟨i, rfl⟩ := hmem
    exact hy_port (.inl i)
  have hR : M.right.evalPhys y = M.right.evalPhys z := by
    apply TreeModel.evalPhys_region
    intro q hq
    have hmem : q ∈ Set.range (rhs emb) :=
      ((ownerKit (height p).count).build (rhs emb)).inside hq
    obtain ⟨i, rfl⟩ := hmem
    exact hy_port (.inr i)
  have hraw : M.rawPhys y = M.rawPhys z := by
    unfold RootModel.rawPhys
    rw [hL, hR]
  have hroot : M.rootOf y = M.rootOf z := by
    unfold RootModel.rootOf
    rw [hraw]
  have hovf : M.ovfOf y ↔ M.ovfOf z := by
    unfold RootModel.ovfOf
    rw [hraw]
  have access : Access p g b zeroInputs e y (height p) :=
    ⟨fun atom => (hy_atom atom).symm, pos, fun o _ => loads o, ⟨input, high⟩⟩
  obtain ⟨A, eq, yes, no⟩ := access.root (hroot.symm ▸ good) (hovf.not.mpr ok)
  rw [← hroot, ← eq]
  exact normPrepared (veto := c) data.table data.fields seek data.inst
    A.rowModel A.root yes A.left A.right data.choices carry ctx credit no
    Prefix.refl (normReserve _ (by decide))

theorem first_of_prepared {ι : Type} {g : Hash} {s : MachineState}
    {c : Fin (newCT 0)} {f : ι → Ans} {xs : List ι}
    (ready : Prepared g c f xs s)
    (win : lost (strictHit c) (matchOffer c) f xs 14 = false) :
    Uniform2752.Reader.Prep.Measure.Owner.first zeroExit g s := by
  obtain ⟨l, I, u, n, b, order, init, pre, zero, size, room⟩ := ready
  have won : Wins c f xs u := by
    rw [Wins, zero, Nat.sub_zero]
    exact win
  obtain ⟨t, k, path, _, typed⟩ := order.run init (by omega) size won
  obtain ⟨l', _, _, _, _, _, back, _⟩ := typed
  exact (at_return (pre.trans path) ⟨⟨l', back.pc⟩, Or.inr back.ok⟩).mpr back.ok

/-! ### 5. Unconditional `Reader.fo` (`focusedOwnerFacts`) -/

private theorem extend_focus_eq_read {D : Finset Query} (C : Calls D)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) (p : Place) (x : D → Ans)
    (v : Uniform2752.Reader.Prep.Measure.Owner.Row D p) {q : Query} (hq : E p q)
    (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D) :
    let A : Basis D :=
      ⟨ownerCarry hb C, focusedEntry input, fun _ _ => Equiv.Perm.refl _,
       ownerCarry_hi hb C, fun _ _ _ _ => rfl⟩
    Uniform2752.Reader.Prep.Measure.Owner.extend p (focus E p v) q =
      A.read p (((layoutDeep D).leaf.place p).install x v) q := by
  intro A
  by_cases hmem : q ∈ D
  · by_cases hrow : row2752 q = some (.leaf p)
    · let j : (layoutDeep D).leaf.J p := Basis.coord hmem hrow
      have hblk : ((layoutDeep D).leaf.block p j).val = q := rfl
      have h1 : Uniform2752.Reader.Prep.Measure.Owner.extend p (focus E p v) q = v j := by
        rw [← hblk, Uniform2752.Reader.Prep.Measure.Owner.on_row, focus, hblk, if_pos hq]
      have h2 : A.read p (((layoutDeep D).leaf.place p).install x v) q = v j := by
        unfold Basis.read
        rw [dif_pos hmem, dif_pos hrow]
        exact ((layoutDeep D).leaf.place p).fresh x v j
      exact h1.trans h2.symm
    · have hno : ¬ ∃ j, ((layoutDeep D).leaf.block p j).val = q := by
        rintro ⟨j, rfl⟩
        exact hrow j.property
      rw [Uniform2752.Reader.Prep.Measure.Owner.extend, dif_neg hno]
      unfold Basis.read
      rw [dif_pos hmem, dif_neg hrow]
  · have hno : ¬ ∃ j, ((layoutDeep D).leaf.block p j).val = q := by
      rintro ⟨j, rfl⟩
      exact hmem j.val.property
    rw [Uniform2752.Reader.Prep.Measure.Owner.extend, dif_neg hno]
    unfold Basis.read
    rw [dif_neg hmem]

def focusedOwnerFacts {D : Finset Query} (hb : _root_.Alias29.U2754.Images.Bank.book ⊆ D)
    (C : Calls D) (input : ShrincsGolf.Input legacy2752.sizes .sign)
    (p : Place) (x : D → Ans) :
    OwnerFacts (Uo₀ hb (focusedCalls C E (focusedEntry input))) p x := by
  let C' := focusedCalls C E (focusedEntry input)
  let one : ∀ q : Query, q.1 = 0 → q ∈ D := fun _ h => hb (_root_.Alias29.U2754.Images.Bank.included h)
  let hdr : Header D 0 p (digit p 0) (upperDigits p 0) :=
    header (p := p) (i := 0) (fun _ => one _ rfl)
  let A : Basis D :=
    ⟨ownerCarry hb C', focusedEntry input, fun _ _ => Equiv.Perm.refl _,
     ownerCarry_hi hb C', fun _ _ _ _ => rfl⟩
  let sp := drawSplit (A.draws hdr x)
  let e := A.cells hdr one x
  let M := fixedModel (height p) zeroInputs e
  refine ownerOfOrders (Uo₀ hb C') p x sp (ownerCarry hb C' p x)
    M.rootOf M.ovfOf
    (model_short (height_count_cases p) ((fixedPorts zeroInputs (height p)).trans e)) ?_
  intro v good ok win
  let z := (sp.equiv v).1
  let g := Uniform2752.Reader.Prep.Measure.Owner.extend p (focus E p v)
  have hread : ∀ i : Ports (height p).count,
      let atom := fixedPorts zeroInputs (height p) i
      g (atom.query p) = z (e atom) := fun i =>
    (extend_focus_eq_read C' input p x v (focused_port_in_E p i) hb).trans
      (A.atom_read hdr one x v _)
  have hprep := synthetic_prepared (focusedEntry_spec input p (ownerCarry hb C' p x))
    e z hread good ok
  have hresp : Alias29.U2752.SignerLog.Scan.OfferWire.answer g p 0 =
      fun j => BitVec.ofFin ((sp.equiv v).2 j) := by
    have h1 : Alias29.U2752.SignerLog.Scan.OfferWire.answer g p 0 = response p g := rfl
    rw [h1]
    have h2 : response p g = response p (A.read p (((layoutDeep D).leaf.place p).install x v)) := by
      funext j
      exact extend_focus_eq_read C' input p x v (focused_draw_in_E hdr j) hb
    rw [h2]
    exact A.draw_response hdr x v
  rw [hresp] at hprep
  have hfirst := first_of_prepared hprep win
  rw [nb_install]
  exact ⟨rfl, hfirst⟩

#print axioms TreeModel.evalPhys_region
#print axioms focused_port_in_E
#print axioms focused_draw_in_E
#print axioms synthetic_prepared
#print axioms first_of_prepared
#print axioms focusedOwnerFacts
end Uniform2752.Reader.FocusedOwner
end
