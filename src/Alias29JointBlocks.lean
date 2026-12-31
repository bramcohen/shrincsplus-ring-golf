import Alias29JointOffer
import Alias29JointDivide
/- Adapted from 2756 Match search routines and S2795 word helpers. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Dp Startup
open ShrincsGolfCandidate.S2795.Wire ShrincsGolfCandidate.S2795.Scheme
open Pre (htCarryT)
def CODE_sg_mt_pad := unpack 32 21 Sections.CODE_sg_mt_pad
def CODE_unrank_wots := unpack 32 53 Sections.CODE_unrank_wots
def CODE_unrank_half := unpack 32 15 Sections.CODE_unrank_half
def CODE_u1_offers := unpack 32 43 Sections.CODE_u1_offers
def CODE_u_stop := unpack 32 18 Sections.CODE_u_stop
def CODE_u_offer := unpack 32 34 Sections.CODE_u_offer
def CODE_u_word := unpack 32 27 Sections.CODE_u_word
def CODE_u_hit := unpack 32 24 Sections.CODE_u_hit
def CODE_u2_root := unpack 32 67 Sections.CODE_u2_root
def CODE_fold_ok := unpack 32 27 Sections.CODE_fold_ok

abbrev WOTS_unrank_wots : Word := 0x6e8#64
open Alias29.Images.Tree (htHeight htN htDeep)
def htBitOffset : Nat → Nat | 0 => 0 | 1 => 9 | 2 => 19 | _ => 28
def metaRow (l : Nat) : List Nat :=
  [htHeight l, htN l, htBitOffset l, htL l, htW l, htV l, htCarryT l, if l = 0 then mTop 4 else mTop (l - 1), K_HIT_144 * htCarryT l, N_HTX l % 2 ^ 64, N_HTX l / 2 ^ 64,
   2 ^ 175 / N_HTX l, dpA l, htDeep l, slotA (1 + htChainOff l), dblN l]
theorem roWords_meta : ∀ l < 4, ∀ i < 16, roWords.getD (16 * l + i) 0 = BitVec.ofNat 64 ((metaRow l).getD i 0) := by decide +kernel

theorem MetaAt.get {s : MachineState} {m : Word} {l i : Nat} (h : MetaAt s m l) (hl : l < 4) (hi : i < 16) :
    s.getMem (m + BitVec.ofNat 64 (8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := (h i hi).trans (roWords_meta l hl i hi)

end Alias29.Images.FieldTree.Sr
namespace Alias29.Images.FieldTree.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Pre (htCarryT)
open Pk (allClob)
open Startup ShrincsGolfCandidate.S2795.Wire
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.Dp
open Alias29.Images.FieldTree
open ShrincsGolfCandidate.S2795.Scheme
open Alias29.Images.FieldTree.Sr ShrincsGolfCandidate.S2795.Scheme

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

abbrev uoP (i : Nat) : Word := Sign.PC_CODE_u_offer + BitVec.ofNat 64 (4 * i)
abbrev uoC (i n : Nat) : List (BitVec 32) := (CODE_u_offer.drop i).take n
abbrev uwP (i : Nat) : Word := Sign.PC_CODE_u_word + BitVec.ofNat 64 (4 * i)
abbrev uwC (i n : Nat) : List (BitVec 32) := (CODE_u_word.drop i).take n
/-- `u_fail`. -/
abbrev ufP : Word := Sign.PC_CODE_u_stop + BitVec.ofNat 64 (4 * 7)

theorem uo_steps (i n : Nat) {r : Result} (h : symRun {} (uoC i n) (uoP i) 60 = some r) (hin : i + n ≤ CODE_u_offer.length) (s : MachineState)
    (hpc : s.pc = uoP i) (ho : r.obligs s) : Steps Sign.image s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub Sections.sign_CODE_u_offer_at i n hin) s hpc ho
theorem uw_steps (i n : Nat) {r : Result} (h : symRun {} (uwC i n) (uwP i) 60 = some r) (hin : i + n ≤ CODE_u_word.length) (s : MachineState)
    (hpc : s.pc = uwP i) (ho : r.obligs s) : Steps Sign.image s r.steps r.cycles (r.toState s) := symRun_sound h (CodeAt.sub Sections.sign_CODE_u_word_at i n hin) s hpc ho

abbrev oA.res : Result := eval% ((symRun {} (uoC 0 5) (uoP 0) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem oA : (symRun {} (uoC 0 5) (uoP 0) 60) = some oA.res := Eq.refl (some oA.res)
#print axioms oA
abbrev oB.res : Result := eval% ((symRun {} (uoC 6 17) (uoP 6) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem oB : (symRun {} (uoC 6 17) (uoP 6) 60) = some oB.res := Eq.refl (some oB.res)
#print axioms oB
abbrev oC.res : Result := eval% ((symRun {} (uoC 23 1) (uoP 23) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem oC : (symRun {} (uoC 23 1) (uoP 23) 60) = some oC.res := Eq.refl (some oC.res)
#print axioms oC
abbrev oD.res : Result := eval% ((symRun {} (uoC 24 1) (uoP 24) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem oD : (symRun {} (uoC 24 1) (uoP 24) 60) = some oD.res := Eq.refl (some oD.res)
#print axioms oD
abbrev oE.res : Result := eval% ((symRun {} (uoC 25 5) (uoP 25) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem oE : (symRun {} (uoC 25 5) (uoP 25) 60) = some oE.res := Eq.refl (some oE.res)
#print axioms oE
abbrev oG.res : Result := eval% ((symRun {} (uoC 30 1) (uoP 30) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem oG : (symRun {} (uoC 30 1) (uoP 30) 60) = some oG.res := Eq.refl (some oG.res)
#print axioms oG
abbrev oH.res : Result := eval% ((symRun {} (uoC 31 2) (uoP 31) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem oH : (symRun {} (uoC 31 2) (uoP 31) 60) = some oH.res := Eq.refl (some oH.res)
#print axioms oH
abbrev wA.res : Result := eval% ((symRun {} (uwC 0 1) (uwP 0) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem wA : (symRun {} (uwC 0 1) (uwP 0) 60) = some wA.res := Eq.refl (some wA.res)
#print axioms wA
abbrev wB.res : Result := eval% ((symRun {} (uwC 1 4) (uwP 1) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem wB : (symRun {} (uwC 1 4) (uwP 1) 60) = some wB.res := Eq.refl (some wB.res)
#print axioms wB
abbrev wC.res : Result := eval% ((symRun {} (uwC 5 3) (uwP 5) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem wC : (symRun {} (uwC 5 3) (uwP 5) 60) = some wC.res := Eq.refl (some wC.res)
#print axioms wC
abbrev wD.res : Result := eval% ((symRun {} (uwC 8 6) (uwP 8) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem wD : (symRun {} (uwC 8 6) (uwP 8) 60) = some wD.res := Eq.refl (some wD.res)
#print axioms wD
abbrev wE.res : Result := eval% ((symRun {} (uwC 14 2) (uwP 14) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem wE : (symRun {} (uwC 14 2) (uwP 14) 60) = some wE.res := Eq.refl (some wE.res)
#print axioms wE
abbrev wF.res : Result := eval% ((symRun {} (uwC 16 1) (uwP 16) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem wF : (symRun {} (uwC 16 1) (uwP 16) 60) = some wF.res := Eq.refl (some wF.res)
#print axioms wF
abbrev wG.res : Result := eval% ((symRun {} (uwC 17 3) (uwP 17) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem wG : (symRun {} (uwC 17 3) (uwP 17) 60) = some wG.res := Eq.refl (some wG.res)
#print axioms wG
abbrev wH.res : Result := eval% ((symRun {} (uwC 20 1) (uwP 20) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem wH : (symRun {} (uwC 20 1) (uwP 20) 60) = some wH.res := Eq.refl (some wH.res)
#print axioms wH
abbrev wI.res : Result := eval% ((symRun {} (uwC 21 2) (uwP 21) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem wI : (symRun {} (uwC 21 2) (uwP 21) 60) = some wI.res := Eq.refl (some wI.res)
#print axioms wI
abbrev wJ.res : Result := eval% ((symRun {} (uwC 23 2) (uwP 23) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem wJ : (symRun {} (uwC 23 2) (uwP 23) 60) = some wJ.res := Eq.refl (some wJ.res)
#print axioms wJ
abbrev wK.res : Result := eval% ((symRun {} (uwC 25 2) (uwP 25) 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem wK : (symRun {} (uwC 25 2) (uwP 25) 60) = some wK.res := Eq.refl (some wK.res)
#print axioms wK
abbrev kA.res : Result := eval% ((symRun {} (CODE_sg_mt_pad.take 12) Sign.PC_CODE_sg_mt_pad 60).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem kA : (symRun {} (CODE_sg_mt_pad.take 12) Sign.PC_CODE_sg_mt_pad 60) = some kA.res := Eq.refl (some kA.res)
#print axioms kA

/-! ### Tools -/

theorem av {n : Nat} (h8 : n % 8 = 0) (hn : n + 8 ≤ 2 ^ 24) : accessValid (BitVec.ofNat 64 n) 8 = true :=
  accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact hn) (by rw [bv_ofNat_toNat_of_lt (by omega)]; exact h8)

theorem ofN_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : a ≠ b) : BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun h' => by
  have := congrArg BitVec.toNat h'; rw [bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb] at this; exact h this

theorem ofN_dec {n : Nat} : BitVec.ofNat 64 (n + 1) + 18446744073709551615#64 = BitVec.ofNat 64 n := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, show BitVec.ofNat 64 1 + 18446744073709551615#64 = 0#64 by decide, BitVec.add_zero]

theorem tabE : 0x200000 ≤ MS_TAB_END := by decide
theorem roLo : Pre.RODATA_LO % 8 = 0 ∧ Pre.RODATA_LO + 512 ≤ 2 ^ 24 := by decide

/-- The words of a metadata row that the offers use. -/
structure MetaU (s : MachineState) (m l : Nat) : Prop where
  L : s.getMem (BitVec.ofNat 64 (m + 24)) = BitVec.ofNat 64 (htL l)
  w : s.getMem (BitVec.ofNat 64 (m + 32)) = BitVec.ofNat 64 (htW l)
  T : s.getMem (BitVec.ofNat 64 (m + 48)) = BitVec.ofNat 64 (htCarryT l)
  lim : s.getMem (BitVec.ofNat 64 (m + 64)) = BitVec.ofNat 64 (K_HIT_144 * htCarryT l)
  N0 : s.getMem (BitVec.ofNat 64 (m + 72)) = BitVec.ofNat 64 (N_HTX l % 2 ^ 64)
  N1 : s.getMem (BitVec.ofNat 64 (m + 80)) = BitVec.ofNat 64 (N_HTX l / 2 ^ 64)
  ba : s.getMem (BitVec.ofNat 64 (m + 88)) = BitVec.ofNat 64 (htBarrettM l)

theorem metaU {s : MachineState} {m l : Nat} (hl : l < 4) (h : MetaAt s (BitVec.ofNat 64 m) l) : MetaU s m l := by
  have g : ∀ i < 16, s.getMem (BitVec.ofNat 64 (m + 8 * i)) = BitVec.ofNat 64 ((metaRow l).getD i 0) := fun i hi => by rw [BitVec.ofNat_add]; exact h.get hl hi
  exact ⟨g 3 (by decide), g 4 (by decide), g 6 (by decide), g 8 (by decide), g 9 (by decide), g 10 (by decide), g 11 (by decide)⟩

theorem numU {l : Nat} (hl : l < 4) : 1 ≤ htL l ∧ htL l ≤ 22 ∧ 2 ≤ htW l ∧ htW l ≤ 64 ∧ 0 < htCarryT l ∧ htCarryT l < 2 ^ 64 ∧
    K_HIT_144 * htCarryT l < 2 ^ 64 ∧ 0 < N_HTX l ∧ htV l ≤ 1000 := by
  interval_cases l <;> decide +kernel

theorem UFix.frame {U : Up} {F pt : Nat} {s t : MachineState} (hU : UpOK U) (h : UFix U s) (hp : pt = UB + 16 ∨ pt = UB + 32) (hF : MS_TAB_END + 48 ≤ F) (hF2 : F + 144 ≤ U.m)
    (hm : MemEqOutside (offR F pt) s t) : UFix U t := by
  have hB : UB = 0x4900 := rfl
  have hE := tabE; have hR := roLo; have hy := hU.y; have hmm := hU.m
  have g : ∀ n, (n < 0x1260 ∨ UB ≤ n ∧ n < UB + 16 ∨ UB + 48 ≤ n ∧ n < UB + 64 ∨ UB + 96 ≤ n ∧ n < UB + 120 ∨ 0x10000 ≤ n ∧ n < 0x200000 ∨ U.m ≤ n ∧ n < 2 ^ 64) →
      t.getMem (BitVec.ofNat 64 n) = s.getMem (BitVec.ofNat 64 n) := fun n hn => hm _ (by
    rw [bv_ofNat_toNat_of_lt (by omega)]; simp only [offR, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
  refine ⟨(g _ (by omega)).trans h.hd, (g _ (by omega)).trans h.tree, (g _ (by omega)).trans h.z6, (g _ (by omega)).trans h.z7, (g _ (by omega)).trans h.cr, (g _ (by omega)).trans h.m, ?_, ?_⟩
  · intro i hi; rw [← h.mt i hi, ← BitVec.ofNat_add]; exact g _ (by omega)
  · intro k hk x hx
    have h1 : dpA U.y ≤ 0x40000 ∧ 0x10000 ≤ dpA U.y := by unfold dpA; split <;> decide
    have h2 := (numU hy.2).2.2.2.2.2.2.2.2
    rw [← h.dp k hk x hx]; exact g _ (by omega)


end Alias29.Images.FieldTree.Sr.UO

