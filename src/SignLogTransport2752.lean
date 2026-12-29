import SignLogAgree2752
import Alias29Rv

/-!
Transport of loaded-code facts from the installed signer to the redesign's sign image
(`docs/reduction/FSOwnerImage2752.md` §1: "for an unchanged interval prove equal fetched
instructions and translate the step induction up to its first exit").

* `Clear pc` : the word index of `pc` is below 7964 and not among the changed words.
* `fetch_eq` : at a clear `pc` (or any misaligned or low `pc`), both images fetch the same.
* `codeAt` : `CodeAt Signer.image pc code` with every word of the window clear gives
  `CodeAt SignerLog.image pc code`.
* `steps` : a `Steps` run of the installed signer transports to the redesign image under any
  invariant `P` that holds at the start, is preserved by the old image's steps, and keeps every
  `P`-state's fetch equal (e.g. via `fetch_eq`).
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv (Steps CodeAt)

/-- The word index of a PC. -/
def idx (pc : Word) : ℕ := (pc.toNat - 0x1000) / 4

/-- A PC whose word is unchanged. -/
def Clear (pc : Word) : Prop := idx pc < 7964 ∧ idx pc ∉ changed

theorem getElem?_eq {i : ℕ} (hi : i < 7964) (hc : i ∉ changed) :
    image.code[i]? = Signer.image.code[i]? := by
  have l1 : image.code.length = 8006 := code_length
  have l2 : Signer.image.code.length = 7964 := Signer.code_length
  have e := same_except i hi hc
  have a : image.code[i]? = some (image.code.getD i 0) := by
    rw [List.getElem?_eq_getElem (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < image.code.length by omega)]
  have b : Signer.image.code[i]? = some (Signer.image.code.getD i 0) := by
    rw [List.getElem?_eq_getElem (by omega)]
    simp [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (show i < Signer.image.code.length by omega)]
  rw [a, b, e]

theorem fetch_eq (s : MachineState) (h : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0 → Clear s.pc) :
    fetch image s = fetch Signer.image s := by
  unfold fetch
  by_cases a : 0x1000 ≤ s.pc.toNat ∧ s.pc.toNat % 4 = 0
  · rw [if_pos a, if_pos a]
    obtain ⟨hi, hc⟩ := h a
    rw [getElem?_eq (i := (s.pc.toNat - 0x1000) / 4) hi hc]
  · rw [if_neg a, if_neg a]

theorem codeAt {pc : Word} {code : List (BitVec 32)} (h : CodeAt Signer.image pc code)
    (clear : ∀ j < code.length, idx pc + j < 7964 ∧ idx pc + j ∉ changed) :
    CodeAt image pc code := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h3, ?_⟩
  have l2 : Signer.image.code.length = 7964 := Signer.code_length
  set m := (pc.toNat - 0x1000) / 4 with hm
  have hidx : idx pc = m := rfl
  rcases Nat.eq_zero_or_pos code.length with h0 | hpos
  · rw [List.length_eq_zero_iff.mp h0]
    exact List.nil_prefix
  obtain ⟨tl, e⟩ := h4
  have old : ∀ j, j < code.length → code[j]? = Signer.image.code[m + j]? := by
    intro j hj
    have := congrArg (fun l => l[j]?) e
    simpa [List.getElem?_append_left hj, List.getElem?_drop] using this
  refine List.prefix_iff_eq_take.mpr (List.ext_getElem? fun j => ?_)
  by_cases hj : j < code.length
  · obtain ⟨c1, c2⟩ := clear j hj
    rw [hidx] at c1 c2
    rw [old j hj, ← getElem?_eq c1 c2]
    simp [List.getElem?_drop, hj]
  · rw [List.getElem?_eq_none (by omega)]
    simp [hj]

theorem steps (P : MachineState → Prop)
    (keep : ∀ u v i, P u → fetch Signer.image u = some i → ordinaryStep u i = some v → P v)
    (same : ∀ u, P u → fetch image u = fetch Signer.image u)
    {s t : MachineState} {k c : ℕ} (hs : P s) (h : Steps Signer.image s k c t) :
    Steps image s k c t := by
  induction h with
  | refl => exact .refl _
  | @step u v w i k c hf ho _ ih =>
    exact .step ((same u hs).trans hf) ho (ih (keep u v i hs hf ho))

#print axioms fetch_eq
#print axioms codeAt
#print axioms steps

end Alias29.U2752.SignerLog
