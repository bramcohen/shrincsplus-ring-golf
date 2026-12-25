import Alias29JointOffer

/-! Statement and proofs; built by the lead before landing.

The judge as a parameter in the specification of one offer and of the second phase. `OneSpec` (Alias29JointOffer) branches on
`decodeHWotsTarget U.y U.cr a` and `skipOK U.y ds`; here the three outcomes are keyed to `(A U).ok a`, `(A U).bad a` and
neither, with the witness of the accepted answer as a parameter `Wit U t a`. Both `A` and `Wit` take `U`, because `U` is bound
inside the statement (it is the quantified leaf), as in `OneSpec`.

* `OneSpecJ image uo hit fail A Wit`: same cycle bound (`48 + cW1`), same frame conditions and the same hypotheses as `OneSpec`;
  accepted: `t.pc = hit`, `Wit U t a`, `x26 = n`, `Val t pt w`; refused: `t.pc = fail` when `j = 0`, else return to `ra` with
  `ub t 120 = j - 1`; neither: return with `j` unchanged and `κ ≤ 48`.
* `oneSpec_iff`: at `A := judgeOld` (that is `accU (skipOK U.y) U.y U.cr`) and `Wit := witOld` (the `WDigs` clause of `OneSpec`),
  the two are equivalent.
* `U2SpecJ`: `U2Spec` with `A U` in `offP` in place of `accU (skipOK U.y) U.y U.cr`, and `Wit U t a` for the accepted pair's
  clause. Statement only.

The statements of `OneSpecJ` and `U2SpecJ` do not mention the decoder, `skipOK`, `WDigs` or `htL`; they occur only in `witOld`, `judgeOld` and the instance lemmas.

Hypotheses of `OneSpec` and `U2Spec` that mention the old decoder: none. `decodeHWotsTarget` and `skipOK` occur only in the
postconditions (the `match` of `OneSpec`, the accepted pair's clause of `U2Spec`) and in the judge `accU` of `offP`. What stays
tied to the old encoding is `U.y` and `U.cr` through `UpOK U`, `UFix U s` and `msgQ U pt v w`; these are not about the judge.
-/
set_option autoImplicit false
namespace Alias29.Images.FieldTree.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Pre (htCarryT)
open Pk (allClob)
open Startup ShrincsGolfCandidate.S2795.Wire
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.Dp
open Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr.Z

set_option maxRecDepth 8000

/-- The witness of an accepted answer in `OneSpec`: the digits that the decoder gives. -/
def witOld (U : Up) (t : MachineState) (a : BitVec 256) : Prop :=
  ∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ skipOK U.y ds = true ∧ WDigs t ds (htL U.y)

/-- The judge of the old specification. -/
def judgeOld (U : Up) : Judge := accU (skipOK U.y) U.y U.cr

/-- **One offer** with the judge `A` and the witness `Wit` as parameters. -/
def OneSpecJ (image : Image) (uo hit fail : Word) (A : Up → Judge) (Wit : Up → MachineState → BitVec 256 → Prop) : Prop :=
  ∀ (s : MachineState) (U : Up) (F pt e n j : Nat) (v w : Node), s.pc = uo → UpOK U → UFix U s → OC U pt s → (pt = UB + 16 ∨ pt = UB + 32) → ub s 136 = BitVec.ofNat 64 pt →
    s.getReg .x2 = BitVec.ofNat 64 F → F % 8 = 0 → MS_TAB_END + 48 ≤ F → F + 144 ≤ U.m → s.getReg .x1 &&& ~~~1#64 = s.getReg .x1 →
    s.getReg .x21 = BitVec.ofNat 64 e → e % 8 = 0 → 0x110000 ≤ e → e + 24 ≤ MS_TAB_END → Val s e w → Val s (fixA pt) v →
    s.getReg .x26 = BitVec.ofNat 64 (n + 1) → n < 2 ^ 32 → ub s 120 = BitVec.ofNat 64 j → j < 2 ^ 32 →
    Amt image s (hQuery (msgQ U pt v w)) (48 + cW1) fun t a κ m => m = 1 ∧ RegsPreserved offClob s t ∧ MemEqOutside (offR F pt) s t ∧
      if (A U).ok a = true then t.pc = hit ∧ Wit U t a ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ Val t pt w
      else if (A U).bad a = true then
        (if j = 0 then t.pc = fail
         else t.pc = s.getReg .x1 ∧ OC U pt t ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ ub t 120 = BitVec.ofNat 64 (j - 1))
      else κ ≤ 48 ∧ t.pc = s.getReg .x1 ∧ OC U pt t ∧ t.getReg .x26 = BitVec.ofNat 64 n ∧ ub t 120 = BitVec.ofNat 64 j

theorem judgeOld_none {U : Up} {a : BitVec 256} (hd : decodeHWotsTarget U.y U.cr a = none) :
    (judgeOld U).ok a = false ∧ (judgeOld U).bad a = false := by
  simp [judgeOld, accU, hd]

theorem judgeOld_ok {U : Up} {a : BitVec 256} {ds : List Nat} (hd : decodeHWotsTarget U.y U.cr a = some ds)
    (hs : skipOK U.y ds = true) : (judgeOld U).ok a = true := by
  simp [judgeOld, accU, hd, hs]

theorem judgeOld_bad {U : Up} {a : BitVec 256} {ds : List Nat} (hd : decodeHWotsTarget U.y U.cr a = some ds)
    (hs : ¬ skipOK U.y ds = true) : (judgeOld U).ok a = false ∧ (judgeOld U).bad a = true := by
  have hs' : skipOK U.y ds = false := by simpa using hs
  simp [judgeOld, accU, hd, hs']

theorem oneSpecJ_of_oneSpec {image : Image} {uo hit fail : Word} (h : OneSpec image uo hit fail) :
    OneSpecJ image uo hit fail judgeOld witOld := by
  intro s U F pt e n j v w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  refine Amt.mono (h s U F pt e n j v w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20)
    le_rfl ?_
  intro t a κ m _ hq
  obtain ⟨hm, hr, hmem, hp⟩ := hq
  refine ⟨hm, hr, hmem, ?_⟩
  cases hd : decodeHWotsTarget U.y U.cr a with
  | none =>
    rw [hd] at hp
    obtain ⟨hok, hbad⟩ := judgeOld_none hd
    rw [if_neg (by simp [hok]), if_neg (by simp [hbad])]
    exact hp
  | some ds =>
    rw [hd] at hp
    dsimp only at hp
    by_cases hs : skipOK U.y ds = true
    · rw [if_pos hs] at hp
      rw [if_pos (judgeOld_ok hd hs)]
      obtain ⟨a1, a2, a3, a4⟩ := hp
      exact ⟨a1, ⟨ds, hd, hs, a2⟩, a3, a4⟩
    · rw [if_neg hs] at hp
      obtain ⟨hok, hbad⟩ := judgeOld_bad hd hs
      rw [if_neg (by simp [hok]), if_pos hbad]
      exact hp

theorem oneSpec_of_oneSpecJ {image : Image} {uo hit fail : Word} (h : OneSpecJ image uo hit fail judgeOld witOld) :
    OneSpec image uo hit fail := by
  intro s U F pt e n j v w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  refine Amt.mono (h s U F pt e n j v w h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20)
    le_rfl ?_
  intro t a κ m _ hq
  obtain ⟨hm, hr, hmem, hp⟩ := hq
  refine ⟨hm, hr, hmem, ?_⟩
  cases hd : decodeHWotsTarget U.y U.cr a with
  | none =>
    obtain ⟨hok, hbad⟩ := judgeOld_none hd
    rw [if_neg (by simp [hok]), if_neg (by simp [hbad])] at hp
    exact hp
  | some ds =>
    by_cases hs : skipOK U.y ds = true
    · rw [if_pos (judgeOld_ok hd hs)] at hp
      obtain ⟨a1, ⟨ds', hd', hs', a2⟩, a3, a4⟩ := hp
      have e1 : ds' = ds := Option.some.inj (hd'.symm.trans hd)
      subst e1
      show (if skipOK U.y ds' = true then _ else _)
      rw [if_pos hs]
      exact ⟨a1, a2, a3, a4⟩
    · obtain ⟨hok, hbad⟩ := judgeOld_bad hd hs
      rw [if_neg (by simp [hok]), if_pos hbad] at hp
      show (if skipOK U.y ds = true then _ else _)
      rw [if_neg hs]
      exact hp

/-- The two specifications are the same statement at the old judge. -/
theorem oneSpec_iff {image : Image} {uo hit fail : Word} :
    OneSpec image uo hit fail ↔ OneSpecJ image uo hit fail judgeOld witOld :=
  ⟨oneSpecJ_of_oneSpec, oneSpec_of_oneSpecJ⟩

/-- **Second phase** with the judge `A` and the witness `Wit` as parameters (statement only). -/
def U2SpecJ (image : Image) (b u2 fail : Word) (A : Up → Judge) (Wit : Up → MachineState → BitVec 256 → Prop) : Prop :=
  ∀ (s : MachineState) (T : Tab) (U : Up) (c : Ctx) (β N k n j st : Nat) (tl tr : Tr) (l r : PSt) (ul ur : List Nat), s.pc = u2 → TabOK T → TabU T → Fits T c (.join β N tl tr) 1 k 0 → UpOK U →
    4 ≤ T.tip0 → MS_TAB_END + 48 ≤ T.F → T.F + 144 ≤ U.m → T.F + 144 ≤ T.tb → 0x5000 ≤ T.hp → (∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w) →
    Env T s → AtN T s 1 → TwoAt T β st l r ul ur s → UFix U s → ub s 112 = BitVec.ofNat 64 n → ub s 120 = BitVec.ofNat 64 j → ub s 144 = 3#64 →
    s.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb → 1 ≤ n → n < 2 ^ 32 → j < 2 ^ 32 →
    Amt image s (offP c (A U) k l r ((pairsP β l r ul ur).filter (newI st)) n j) (u2C β st l r ul ur j + 60 * n) fun t y κ m =>
      RegsPreserved allClob s t ∧ MemEqOutside (u2R T) s t ∧ t.getReg .x2 = BitVec.ofNat 64 T.F ∧ m ≤ n ∧ κ ≤ u2C β st l r ul ur j + 60 * m ∧
      match y with
      | .inl (some (p, a)) => t.pc = ad b 82 ∧ Env T t ∧ p ∈ (pairsP β l r ul ur).filter (newI st) ∧ ub t 144 = 1#64 ∧ MsgAt U (l.at' p.1) (r.at' p.2) t ∧
          t.getMem (BitVec.ofNat 64 (T.F + 104)) = BitVec.ofNat 64 T.tb ∧ t.getReg .x9 = BitVec.ofNat 64 T.tb ∧
          t.getMem (BitVec.ofNat 64 (T.hp + 88)) = BitVec.ofNat 64 p.1 ∧ t.getMem (BitVec.ofNat 64 (T.hp + 120)) = BitVec.ofNat 64 p.2 ∧
          Wit U t a
      | _ => t.pc = fail

#print axioms judgeOld_none
#print axioms judgeOld_ok
#print axioms judgeOld_bad
#print axioms oneSpec_iff

end Alias29.Images.FieldTree.Sr.UO
