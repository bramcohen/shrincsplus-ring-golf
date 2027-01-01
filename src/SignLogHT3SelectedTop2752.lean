import SignLogHT3LeafReturned2752
import SignLogA5JointReturn2752
import SignLogA5History2752

/-! # Selected top tree recovery and HT3 label agreement (`ReaderUpperAcross2752.md` §§7–8, `4.2.1.2.1.1.7`)

Formalizes `docs/reduction/ReaderUpperAcross2752.md` §§7–8:
* `livePath_to_prefix`: converts any `LivePath image h s t n` into `Prefix image h returnedPC s t n`.
* `selectedTop`: given `x : A5.Paid` and `evalWithAnswerFn x.h (fullPass (inputLeaves x.h x.sk)) = some a`,
  produces `t` satisfying `LogCap.BootProof.Returned x.sk x.m x.h x.roots t ∧ atPair t a`.
* `atTree_of_atPair`: strong induction on `2 ≤ i < 824` showing that two states `s, t` with
  `atPair s a` and `atPair t a` share a common subtree `b` at `(i, SaveTop.source s i)` and
  `(i, SaveTop.source t i)`, hence agree on low and high words at `SaveTop.source`.
* `label_eq_of_fullPass`: transports the low/high words through `Returned.boot` and
  `AttachedEntry.saved` to prove `HT3.label dx r = HT3.label dy r` for every `r < 412` whenever
  two `A5.Launch` runs have equal `fullPass` tree pairs (`4.2.1.2.1.1.7`).
* `targetAcross`: specializes `label_eq_of_fullPass` at `x.p = y.p` to `wx.getMem 0x18f0 = wy.getMem 0x18f0`.
-/

namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.FieldTree (Node)
open Alias29.U2752.Top (Tree fullPass root scanFull)
open Alias29.U2752.Signer.Scan (HT3)
open Alias29.U2752.SignerLog (image matched_blocks top_call_code code_length)
open Alias29.U2752.SignerLog.HT3Return (topCut top_blocks top_call top_path)
open Alias29.U2752.SignerLog.HT3Clear (returnedPC dualTrace)
open Alias29.U2752.SignerLog.Scan.TargetStages.Issue (Prefix)
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry (A5)
open Alias29.U2752.LogCap (tailEntry)
open Alias29.U2752.LogCap.BootProof (Returned top_of_front pricedReturn)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

/-! ## 1. `selectedTop` (`ReaderUpperAcross2752.md` §7) -/

/-- Convert a `LivePath` (which never visits `0x1010` before its end) into `Prefix image h returnedPC`. -/
theorem livePath_to_prefix {h : Hash} {s t : MachineState} {n : ℕ}
    (lp : SignerLog.HT3Return.LivePath image h s t n) :
    Prefix image h returnedPC s t n := by
  induction lp with
  | refl => exact .refl _
  | @step s t u i n go op run _ ih =>
    rw [Nat.add_comm n 1]
    exact (Prefix.ordinary go op run).trans ih
  | @hash s u n go op mode valid _ ih =>
    rw [Nat.add_comm n 1]
    exact (Prefix.hash go op mode valid).trans ih

/-- Identify a `BootProof.Returned` state carrying `atPair t a` for the exact `fullPass` tree pair `a`
(`ReaderUpperAcross2752.md` §7). -/
theorem selectedTop (x : A5.Paid) {a : Tree × Tree}
    (got : evalWithAnswerFn x.h (fullPass (inputLeaves x.h x.sk)) = some a) :
    ∃ t, Returned x.sk x.m x.h x.roots t ∧ atPair t a := by
  obtain ⟨L, s, d, front, seek, arr⟩ := (signer_seek x.sk x.m x.h).arrival
  have sim := walk (top_blocks matched_blocks) (top_call top_call_code) seek
  obtain ⟨t, c, m, out, _, _, run⟩ :=
    top_path x.h code_length sim (fun _ _ _ ex _ => ex.pc)
  have full := arr.trans run
  have ap : atPair t a := out.pair_tree a got
  obtain ⟨hit, pair, chosen, kept⟩ := out.success front x.top
  have p1 : Prefix image x.h returnedPC (Signer.Entry.treeState (tailEntry x.sk x.m)) t (d + m) :=
    livePath_to_prefix full.live
  obtain ⟨_, v, k, _, back, cap, priced, _⟩ := pricedReturn x.sk x.m x.h
  have ref := (dualTrace priced).2.1
  have fa := p1.finish (.inl out.pc) (show d + m ≤ (d + m) + k by omega)
  have fb := ref.finish (.inl back.2.1) (show k ≤ (d + m) + k by omega)
  have len : d + m = k := congrArg Prod.snd (fa.symm.trans fb)
  have le : d + m ≤ 4416094483 := by omega
  obtain ⟨tb, span⟩ := top_of_front (sk := x.sk) (m := x.m) (p := x.roots) out.pc chosen kept
  have htr := full.trace
  rw [← calls_root x.h x.sk] at htr
  exact ⟨t, Returned.of_top_back tb hit pair span le full.observed htr, ap⟩

/-! ## 2. Strong induction on `2 ≤ i < 824` (`ReaderUpperAcross2752.md` §8) -/

/-- Strong induction on `2 ≤ i < 824`: two states with `atPair s a` and `atPair t a` share a
common subtree `b` at `(i, SaveTop.source s i)` and `(i, SaveTop.source t i)`. -/
theorem atTree_of_atPair {s t : MachineState} {a : Tree × Tree}
    (hs : atPair s a) (ht : atPair t a) :
    ∀ i, 2 ≤ i → i < 824 →
      ∃ b : Tree, atTree s i (Signer.SaveTop.source s i) b ∧
        atTree t i (Signer.SaveTop.source t i) b := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hlo hhi
    by_cases h4 : i < 4
    · rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl
      · refine ⟨a.1, ?_, ?_⟩
        · simpa [Signer.SaveTop.source] using hs.1
        · simpa [Signer.SaveTop.source] using ht.1
      · refine ⟨a.2, ?_, ?_⟩
        · simpa [Signer.SaveTop.source] using hs.2
        · simpa [Signer.SaveTop.source] using ht.2
    · have hhalf_lo : 2 ≤ i / 2 := by omega
      have hhalf_lt : i / 2 < i := by omega
      have hhalf_hi : i / 2 < 824 := by omega
      obtain ⟨b, hbs, hbt⟩ := ih (i / 2) hhalf_lt hhalf_lo hhalf_hi
      cases b with
      | low v k n =>
        have h412 : 412 ≤ i / 2 := hbs.2.1
        omega
      | up v k bl br =>
        have hsrc_s : Signer.SaveTop.source s i =
            Signer.SaveTop.ptr (s.getMem (Signer.SaveTop.source s (i / 2) + 16)) (i % 2) := by
          conv_lhs => unfold Signer.SaveTop.source
          rw [if_neg h4]
        have hsrc_t : Signer.SaveTop.source t i =
            Signer.SaveTop.ptr (t.getMem (Signer.SaveTop.source t (i / 2) + 16)) (i % 2) := by
          conv_lhs => unfold Signer.SaveTop.source
          rw [if_neg h4]
        rw [hsrc_s, hsrc_t]
        rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with hpar | hpar
        · rw [hpar]
          have heq : 2 * (i / 2) = i := by omega
          rw [← heq]
          exact ⟨bl, hbs.2.2.2.2.2.1, hbt.2.2.2.2.2.1⟩
        · rw [hpar]
          have heq : 2 * (i / 2) + 1 = i := by omega
          rw [← heq]
          exact ⟨br, hbs.2.2.2.2.2.2, hbt.2.2.2.2.2.2⟩

private theorem atTree_words_eq {s t : MachineState} {i : ℕ} {ps pt : Word} {b : Tree}
    (hs : atTree s i ps b) (ht : atTree t i pt b) :
    s.getMem ps = t.getMem pt ∧ s.getMem (ps + 8) = t.getMem (pt + 8) := by
  cases b with
  | low _ _ _ => exact ⟨hs.2.2.2.1.trans ht.2.2.2.1.symm, hs.2.2.2.2.1.trans ht.2.2.2.2.1.symm⟩
  | up _ _ _ _ => exact ⟨hs.2.2.2.1.trans ht.2.2.2.1.symm, hs.2.2.2.2.1.trans ht.2.2.2.2.1.symm⟩

/-- Transport low and high words from `selectedTop`'s `Returned` state `s` to the `A5.Launch`
decoded state `d` through `Returned.boot` and `AttachedEntry.saved` (`ReaderUpperAcross2752.md` §7). -/
theorem launch_words_of_selectedTop {x : A5.Paid} {d w s : MachineState}
    (lx : A5.Launch x d w) (rs : Returned x.sk x.m x.h x.roots s)
    {i : ℕ} (hlo : 2 ≤ i) (hhi : i < 824) :
    d.getMem (HT3.ptr i) = s.getMem (Signer.SaveTop.source s i) ∧
    d.getMem (HT3.ptr i + 8) = s.getMem (Signer.SaveTop.source s i + 8) := by
  have b1 := rs.boot.1.path.saved i hlo hhi
  have b2 := x.returned.boot.1.path.saved i hlo hhi
  have b3 := (lx.hit.saved x.scan.carry.path).saved i hlo hhi
  exact ⟨b3.low.trans (b2.low.symm.trans b1.low),
         b3.high.trans (b2.high.symm.trans b1.high)⟩

/-- Equality of every saved HT3 sibling label across two `A5.Launch` runs with equal `fullPass`
tree pairs (`ReaderUpperAcross2752.md` §8, `4.2.1.2.1.1.7`). -/
theorem label_eq_of_fullPass {x y : A5.Paid} {dx wx dy wy : MachineState} {a : Tree × Tree}
    (lx : A5.Launch x dx wx) (ly : A5.Launch y dy wy)
    (gx : evalWithAnswerFn x.h (fullPass (inputLeaves x.h x.sk)) = some a)
    (gy : evalWithAnswerFn y.h (fullPass (inputLeaves y.h y.sk)) = some a)
    (r : ℕ) (hr : r < 412) :
    HT3.label dx r = HT3.label dy r := by
  obtain ⟨s, rs, aps⟩ := selectedTop x gx
  obtain ⟨t, rt, apt⟩ := selectedTop y gy
  have hsb := HT3.sibling_bounds hr (Nat.zero_le _)
  obtain ⟨b, hbs, hbt⟩ := atTree_of_atPair aps apt (HT3.sibling r 0) hsb.1 hsb.2
  obtain ⟨hlo_st, hhi_st⟩ := atTree_words_eq hbs hbt
  obtain ⟨hlo_x, hhi_x⟩ := launch_words_of_selectedTop lx rs hsb.1 hsb.2
  obtain ⟨hlo_y, hhi_y⟩ := launch_words_of_selectedTop ly rt hsb.1 hsb.2
  unfold HT3.label
  rw [hlo_x, hhi_x, hlo_y, hhi_y, hlo_st, hhi_st]

/-- Equality of carried HT2 targets across two `A5.Launch` runs at the same place with equal
`fullPass` tree pairs (`ReaderUpperAcross2752.md` §8). -/
theorem targetAcross {x y : A5.Paid} {d w e f : MachineState} {a : Tree × Tree}
    (lx : A5.Launch x d w) (ly : A5.Launch y e f) (place : x.p = y.p)
    (gx : evalWithAnswerFn x.h (fullPass (inputLeaves x.h x.sk)) = some a)
    (gy : evalWithAnswerFn y.h (fullPass (inputLeaves y.h y.sk)) = some a) :
    w.getMem 0x18f0 = f.getMem 0x18f0 := by
  rw [lx.top.target, ly.top.target, place]
  exact congrArg (fun n => HT3.word (n % 55304))
    (label_eq_of_fullPass lx ly gx gy y.p.2.2.2.val y.p.2.2.2.isLt)

#print axioms livePath_to_prefix
#print axioms selectedTop
#print axioms atTree_of_atPair
#print axioms launch_words_of_selectedTop
#print axioms label_eq_of_fullPass
#print axioms targetAcross
end Alias29.U2752.Top.Mem.SignerHeap
