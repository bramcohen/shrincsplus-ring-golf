import Uniform2752CoupledQuarter

/-! Middle calls, Uniform2754WorkerThreePhysicalMenu.md §4.2, as a gated `Family`.

A cell is a `Wire.Ring` packet that is a middle call (`kind`): a unary, or a half pair with nonce
zero, on an active block at an actual site.  Its live operands are `[x]` or `[x, y]`.  The record
of §3 gives the candidates at the cell: one per examined index, with a source per operand slot,
either a fixed label or a variable `j`, and the prepared word.  `hid es j` says that variable
`j` is not exposed by C at `es` (a parameter).

The rule: scan the candidates in order; skip one whose operand is a hidden variable; at the first
whose operand values equal the live operands, return its word; otherwise `none`.  The test `Hit`
is the single §4.2 test: for a unary, the live operand equals the hidden selected label one
degree up; for a half pair, the first eligible side (selected zero hidden, operand outside its
`E`) equals the selected zero.

`middle` proves both family laws.  The law for a skipped match is the §4.2 argument, from these
named record properties (§§3.1–3.3):
* `VarSel`: a variable source is the selected label (unary) or the selected zero on its side
  (half pair);
* `FixedIn`: a fixed source on a half-pair side lies in `E` of that side's selected zero;
* `ValOut` ((3)): the actual value of a variable lies outside its `E`;
* `Unique` (§3.2): at most one candidate matches the live operands.
-/

set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Alias29.U2752.Coupled (Adaptive destFull dest_fresh dest_same Cells exchange sum_transfer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Channel.Live

open _root_.Alias29.Contest
open Alias29.U2752.PlayerPath (hits hitPairs pair_count)



variable {sz : Sizes} {K : Type}

open Uniform2754.Calls.Wire (Ring)

inductive MKind where
  | unary
  | half
  | none

inductive Src (V : Type) where
  | fixed (a : Lab)
  | var (j : V)

/-- The middle-call record data. -/
structure MData (V : Type) where
  kind : Ring → MKind
  cands : Ring → List (List (Src V) × BitVec 256)
  val : V → Lab
  E : V → Set Lab
  selU : Ring → Option V
  sel : Ring → Bool → V

variable {V : Type} (M : MData V) (hid : History sz → V → Prop)

def MData.srcVal : Src V → Lab
  | .fixed a => a
  | .var j => M.val j

def MData.ops (r : Ring) : List Lab :=
  match M.kind r with
  | .unary => [r.x]
  | .half => [r.x, r.y]
  | .none => []

def MData.Match (r : Ring) (c : List (Src V) × BitVec 256) : Prop := c.1.map M.srcVal = M.ops r

def Skipped (es : History sz) (c : List (Src V) × BitVec 256) : Prop :=
  ∃ j, Src.var j ∈ c.1 ∧ hid es j

def MData.Presc (r : Ring) : Prop := ∃ c ∈ M.cands r, M.Match r c

def MData.word (r : Ring) : BitVec 256 :=
  @dite _ (M.Presc r) (Classical.propDecidable _) (fun h => h.choose.2) (fun _ => 0)

def MData.pick (es : History sz) (r : Ring) : Option (List (Src V) × BitVec 256) :=
  (M.cands r).find? (fun c => @decide (M.Match r c ∧ ¬ Skipped hid es c) (Classical.propDecidable _))

def MData.ans (es : History sz) (r : Ring) : Option (BitVec 256) := (M.pick hid es r).map Prod.snd

def MData.Elig (es : History sz) (r : Ring) (b : Bool) : Prop :=
  hid es (M.sel r b) ∧ (if b then r.y else r.x) ∉ M.E (M.sel r b)

/-- The single §4.2 test. -/
def MData.Hit (es : History sz) (r : Ring) : Prop :=
  match M.kind r with
  | .unary => ∃ j, M.selU r = some j ∧ hid es j ∧ r.x = M.val j
  | .half => (M.Elig hid es r false ∧ r.x = M.val (M.sel r false)) ∨
      (¬ M.Elig hid es r false ∧ M.Elig hid es r true ∧ r.y = M.val (M.sel r true))
  | .none => False

/-- **Named record property.**  Variable sources are the selected label or zeros. -/
def VarSel : Prop :=
  (∀ r c j, M.kind r = .unary → c ∈ M.cands r → Src.var j ∈ c.1 → M.selU r = some j) ∧
  (∀ r c s0 s1 j, M.kind r = .half → c ∈ M.cands r → c.1 = [s0, s1] →
    (s0 = .var j → j = M.sel r false) ∧ (s1 = .var j → j = M.sel r true))

/-- **Named record property.**  Fixed half-pair sources lie in `E` of the side's selected zero. -/
def FixedIn : Prop :=
  ∀ r c s0 s1 a, M.kind r = .half → c ∈ M.cands r → c.1 = [s0, s1] →
    (s0 = .fixed a → a ∈ M.E (M.sel r false)) ∧ (s1 = .fixed a → a ∈ M.E (M.sel r true))

/-- **Named record property** ((3)).  A variable's value lies outside its `E`. -/
def ValOut : Prop := ∀ j, M.val j ∉ M.E j

/-- **Named record property** (§3.2).  At most one candidate matches. -/
def UniqueM : Prop := ∀ r c c', c ∈ M.cands r → c' ∈ M.cands r → M.Match r c → M.Match r c' → c = c'

variable {M hid}

theorem skip_hit (vs : VarSel M) (fi : FixedIn M) (vo : ValOut M) {es : History sz} {r : Ring}
    {c : List (Src V) × BitVec 256} (cm : c ∈ M.cands r) (hm : M.Match r c)
    (sk : Skipped hid es c) : M.Hit hid es r := by
  obtain ⟨j, jm, hj⟩ := sk
  unfold MData.Match MData.ops at hm
  unfold MData.Hit
  cases hk : M.kind r with
  | none =>
    rw [hk] at hm
    simp only [List.map_eq_nil_iff] at hm
    rw [hm] at jm
    cases jm
  | unary =>
    rw [hk] at hm
    obtain ⟨cs, cw⟩ := c
    simp only at hm jm
    rcases cs with _ | ⟨s, _ | ⟨s', tl⟩⟩
    · simp at hm
    swap
    · simp at hm
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
      simp only [List.mem_singleton] at jm
      subst jm
      exact ⟨j, vs.1 r _ j hk cm (by simp), hj, hm.symm⟩
  | half =>
    rw [hk] at hm
    obtain ⟨cs, cw⟩ := c
    simp only at hm jm
    rcases cs with _ | ⟨s0, _ | ⟨s1, _ | ⟨s2, tl⟩⟩⟩
    · simp at hm
    · simp at hm
    swap
    · simp at hm
    · simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hm
      obtain ⟨h0, h1⟩ := hm
      have vsel := fun j => vs.2 r _ s0 s1 j hk cm rfl
      have fin := fun a => fi r _ s0 s1 a hk cm rfl
      -- the value on side 0 is the selected zero, or lies in its E
      have side0 : r.x = M.val (M.sel r false) ∨ r.x ∈ M.E (M.sel r false) := by
        cases s0 with
        | var j0 =>
          left
          rw [← h0, (vsel j0).1 rfl]
          rfl
        | fixed a =>
          right
          rw [← h0]
          exact (fin a).1 rfl
      by_cases e0 : M.Elig hid es r false
      · left
        refine ⟨e0, ?_⟩
        rcases side0 with s | s
        · exact s
        · exact absurd s e0.2
      · right
        refine ⟨e0, ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at jm
        rcases jm with jm | jm
        · subst jm
          have js := (vsel j).1 rfl
          subst js
          exfalso
          apply e0
          refine ⟨hj, ?_⟩
          show r.x ∉ _
          rw [← h0]
          exact vo _
        · subst jm
          have js := (vsel j).2 rfl
          subst js
          have ry : r.y = M.val (M.sel r true) := h1.symm
          refine ⟨⟨hj, ?_⟩, ry⟩
          show r.y ∉ _
          rw [ry]
          exact vo _

variable (M hid)

def MData.decode (q : Query) : Option Ring :=
  @dite _ (∃ r : Ring, (M.kind r = .unary ∨ M.kind r = .half) ∧ q.1 = 0 ∧ r.packet = q.2.toNat)
    (Classical.propDecidable _) (fun h => some h.choose) (fun _ => none)

theorem MData.dec_enc (q : Query) (r : Ring) (e : M.decode q = some r) : q = ringQuery r := by
  unfold MData.decode at e
  split at e
  · next h =>
    cases e
    obtain ⟨-, h0, hv⟩ := h.choose_spec
    exact query_eq h0 (Ring.bound _) hv
  · cases e

/-- A middle packet's decoding depends on its kind, independently of candidate labels. -/
theorem MData.decode_ring (r : Ring) (kind : M.kind r = .unary ∨ M.kind r = .half) :
    M.decode (ringQuery r) = some r := by
  have packet : (ringQuery r).2.toNat = r.packet := by
    simp [ringQuery, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r.bound]
  unfold MData.decode
  split
  · next h => exact congrArg some (Ring.unique (h.choose_spec.2.2.trans packet))
  · next h => exact (h ⟨r, kind, rfl, packet.symm⟩).elim

/-- The middle-call family. -/
def middle (vs : VarSel M) (fi : FixedIn M) (vo : ValOut M) (un : UniqueM M) : Family sz K where
  C := Ring
  fin := inferInstance
  decode := M.decode
  enc := ringQuery
  dec_enc := M.dec_enc
  Presc := M.Presc
  word := M.word
  ans es r _ := M.ans hid es r
  Hit es r _ := M.Hit hid es r
  free_law es r _ np := by
    unfold MData.ans MData.pick
    rw [List.find?_eq_none.mpr]
    · rfl
    intro c cm pc
    exact np ⟨c, cm, (@of_decide_eq_true _ (Classical.propDecidable _) pc).1⟩
  presc_law es r _ ps a := by
    by_contra nh
    apply a
    obtain ⟨c0, c0m, c0h⟩ := ps
    have ns : ¬ Skipped hid es c0 := fun sk => nh (skip_hit vs fi vo c0m c0h sk)
    have wr : M.word r = c0.2 := by
      unfold MData.word
      rw [dif_pos ⟨c0, c0m, c0h⟩]
      have s := (⟨c0, c0m, c0h⟩ : M.Presc r).choose_spec
      rw [un r _ _ s.1 c0m s.2 c0h]
    unfold MData.ans MData.pick
    cases f : (M.cands r).find? (fun c => @decide (M.Match r c ∧ ¬ Skipped hid es c)
      (Classical.propDecidable _)) with
    | none =>
      exfalso
      exact List.find?_eq_none.mp f c0 c0m
        (@decide_eq_true _ (Classical.propDecidable _) ⟨c0h, ns⟩)
    | some c =>
      have pf := List.find?_some f
      have pc := @of_decide_eq_true _ (Classical.propDecidable _) pf
      have cm := List.mem_of_find?_eq_some f
      rw [un r _ _ cm c0m pc.1 c0h, wr]
      rfl

private theorem paired_scan {α β : Type} (p q : α → Bool) (out : α → β)
    {xs ys : List α} (pairing : List.Forall₂
      (fun a b => p a = q b ∧ (p a = true → out a = out b)) xs ys) :
    (xs.find? p).map out = (ys.find? q).map out := by
  induction pairing with
  | nil => rfl
  | @cons a b xs ys h _ ih =>
    rw [List.find?_cons, List.find?_cons, ← h.1]
    cases e : p a with
    | false => exact ih
    | true => exact congrArg some (h.2 e)

/-- The middle answer is preserved when a changed hidden label can only occur in skipped candidates. -/
theorem MData.ans_replay {sz : Sizes} {D : Type} (M N : MData D)
    (hid : History sz → D → Prop) (es : History sz) (r : Ring) (j : D)
    (hidden : hid es j) (off : ∀ k, k ≠ j → M.val k = N.val k)
    (kind : M.kind r = N.kind r)
    (pairs : List.Forall₂ (fun (a b : List (Src D) × BitVec 256) =>
      a.1 = b.1 ∧ (¬ Skipped hid es a → a.2 = b.2)) (M.cands r) (N.cands r)) :
    M.ans hid es r = N.ans hid es r := by
  unfold MData.ans MData.pick
  apply paired_scan
  induction pairs with
  | nil => exact .nil
  | @cons a b xs ys h _ ih =>
    refine .cons ?_ ih
    have skip : Skipped hid es a ↔ Skipped hid es b := by
      unfold Skipped
      rw [h.1]
    by_cases skipped : Skipped hid es a
    · simp [skipped, skip.mp skipped]
    have vals : a.1.map M.srcVal = a.1.map N.srcVal := by
      apply List.map_congr_left
      intro t mem
      cases t with
      | fixed => rfl
      | var k =>
        have ne : k ≠ j := by
          intro eq
          subst k
          exact skipped ⟨j, mem, hidden⟩
        exact off k ne
    have matchEq : M.Match r a ↔ N.Match r b := by
      unfold MData.Match MData.ops
      rw [vals, h.1, kind]
    refine ⟨?_, fun _ => h.2 skipped⟩
    simp only [matchEq, skip]

#print axioms paired_scan
#print axioms MData.decode_ring
#print axioms MData.ans_replay
#print axioms skip_hit
#print axioms middle
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
