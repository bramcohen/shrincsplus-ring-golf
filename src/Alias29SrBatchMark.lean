import Alias29SrBatchLoop
/- Adapted from 2756 Match search routines. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
section E1SrBatchMark

/-! # Tree search, second phase: `ms_mark`, and from `m2_full` to `m2_go` (the known pairs of a node) -/

namespace Alias29.Images.FieldTree.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.Dp Alias29.Images.Startup
open Alias29.Images.Pk (allClob hashBufRange)
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.Dp

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

/-- Clearing the same places makes `MS_MARK` 0 again. -/
theorem unmark_loop (F : List PEnt) (x y : Nat) : (withL F x).foldl (fun (m : Nat → Nat) j => Function.update m (F.getD j default).ri 0) (mark F x) y = 0 := by
  have key : ∀ (l : List Nat) (m : Nat → Nat), l.foldl (fun (m : Nat → Nat) j => Function.update m (F.getD j default).ri 0) m y = if ∃ j ∈ l, (F.getD j default).ri = y then 0 else m y := by
    intro l
    induction l with
    | nil => intro m; simp
    | cons j l ih =>
      intro m
      rw [List.foldl_cons, ih]
      by_cases h1 : ∃ i ∈ l, (F.getD i default).ri = y
      · obtain ⟨i, hi, e⟩ := h1
        rw [if_pos ⟨i, hi, e⟩, if_pos ⟨i, List.mem_cons_of_mem _ hi, e⟩]
      · rw [if_neg h1]
        by_cases h2 : (F.getD j default).ri = y
        · rw [if_pos ⟨j, List.mem_cons_self, h2⟩, ← h2, Function.update_self]
        · rw [if_neg (by rintro ⟨i, hi, e⟩; rcases List.mem_cons.1 hi with rfl | hi; exacts [h2 e, h1 ⟨i, hi, e⟩]), Function.update_of_ne (Ne.symm h2)]
  rw [key]
  split_ifs with h
  · rfl
  · exact mark_zero fun j hj e => h ⟨j, hj, e⟩

abbrev mk0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  ⟨⟨RegFile.init, [(⟨(some (.reg .x2)), 120#64⟩, (.reg .x1))], [.valid ⟨(some (.reg .x2)), 120#64⟩ 8]⟩, (.c 0x1004#64), .fuel, 1, 1⟩
theorem mk0 : (symRun {} (bm 0 1) 0x1000#64 1) = some mk0.res := by rfl
abbrev mk1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x27) (.c 3#64))
  ⟨⟨{ RegFile.init with r1 := (.ld (.bin .add (.reg .x2) (.c 120#64))), r5 := (.ld (.bin .add e0 (.c 0x117ff8#64))), r6 := e0, r14 := (.bin .sub (.c 0#64) (.reg .x14)), r31 := (.c 0x124000#64) }, [], [.valid ⟨(some e0), 0x117ff8#64⟩ 8, .valid ⟨(some (.reg .x2)), 120#64⟩ 8]⟩, (.c 0x101c#64), .fuel, 7, 7⟩
theorem mk1 : (symRun {} (bm 2 7) 0x1000#64 7) = some mk1.res := by rfl

/-- `ms_mark` for a list `l` of entries. -/
theorem mark_core (hc : SrAt image b) {T : Tab} (h : TabOK T) {s : MachineState} {i x ny : Nat} {F : List PEnt} (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 467)
    (hx : x < 6144) (r27 : s.getReg .x27 = BitVec.ofNat 64 (x + 1)) {on : Bool} (r14 : s.getReg .x14 = if on then 1#64 else 0#64) (hny : ny ≤ 6144) (hF : F.length ≤ 11776)
    (hR : F.length ≤ T.room i) (hri : ∀ e ∈ F, e.ri < ny) (hL : Lws s (T.eb i) F) {l : List Nat} (hl : ∀ j ∈ l, j < F.length)
    (hk : Lk s (s.getMem (BitVec.ofNat 64 (aHL + 8 * x))).toNat l) {f : Nat → Nat} (hf : Wds s aMK ny f) :
    ∃ t n k, n ≤ k ∧ k ≤ 18 * l.length + 20 ∧ Steps image s n k t ∧
      Wds t aMK ny (l.foldl (fun m j => Function.update m (F.getD j default).ri (if on then j + 1 else 0)) f) ∧ Ret s t leafClob [(T.F + 120, T.F + 128), (aMK, aMK + 8 * ny)] := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aHL = 0x118000 := rfl
  have q2 : aMK = 0x124000 := rfl
  have q3 : aHN = 0x172000 := rfl
  obtain ⟨F8, F0, F1⟩ := h.F
  obtain ⟨-, e8, e0, e1⟩ := h.eb i hi
  -- save ra
  have r0 := symRun_reloc mk0 rfl (CodeAt.sub hc.mark 0 1 (by decide)) s (hpc.trans (BitVec.add_zero _).symm)
    (by simp only [Result.obligs, mk0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]; rw [e.sp]; exact (ad8 T.F 120).symm ▸ ok (by omega) (by omega))
  have p0 : mk0.res.pc.eval s + (ad b 467 + BitVec.ofNat 64 (4 * 0) - 0x1000#64) = ad (ad b 467) 1 := by dsimp only [mk0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p0] at r0
  have g0 : RegsPreserved [] s (mk0.res.st.toState s (ad (ad b 467) 1)) := SymState.regsPreserved rfl s _
  have m0 : ∀ a, (mk0.res.st.toState s (ad (ad b 467) 1)).getMem a = if a = BitVec.ofNat 64 (T.F + 120) then s.getReg .x1 else s.getMem a := fun a => by
    rw [← ad8, ← e.sp]; rfl
  have q0 : (mk0.res.st.toState s (ad (ad b 467) 1)).pc = ad (ad b 467) 1 := rfl
  generalize mk0.res.st.toState s (ad (ad b 467) 1) = s0 at *
  have o0 : MemEqOutside [(T.F + 120, T.F + 128)] s s0 := memOut m0 (by omega) (by omega)
  -- ms_base
  obtain ⟨s1, r1, q1, ra1, g1, m1⟩ := callS (i := 1) hc.mark rfl rfl s0 q0
  have k1 : ∀ r, r ≠ .x1 → s1.getReg r = s.getReg r := fun r hr => (g1 r (by simpa using hr)).trans (g0 r (by simp))
  have o1 : MemEqOutside [(T.F + 120, T.F + 128)] s s1 := fun a ha => (m1 a).trans (o0 a ha)
  have e1' : ∀ k < 8, s1.getMem (BitVec.ofNat 64 (T.row i + 8 * k)) = T.w i.log2 k := fun k hk => by
    have h1 := log2_lt h hi
    have h2 := h.tb
    have h3 := (h.tbo (T.row i + 8 * k) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).1
    unfold Scr at h3
    rw [o1 _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by unfold Tab.row; omega)]; dsimp only; omega)]
    exact rowW h e hi hk
  have q1' : s1.pc = ad b 361 := by
    rw [q1]; unfold ad; rw [BitVec.add_assoc, BitVec.add_assoc]; rfl
  obtain ⟨s2, r2, x13, q2, g2, m2⟩ := base_core hc h hi (e1' 0 (by omega)) (e1' 1 (by omega)) ⟨(k1 _ (by decide)).trans hA.1, (k1 _ (by decide)).trans hA.2⟩ q1'
  rw [ra1, adEven hc.mark] at q2
  have k2 : ∀ r ∉ [Reg.x1, .x5, .x6, .x13], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    exact (g2 r (by simp [hr])).trans (k1 r hr.1)
  have o2 : MemEqOutside [(T.F + 120, T.F + 128)] s s2 := fun a ha => (m2 a).trans (o1 a ha)
  have l2 : s2.getMem (s2.getReg .x2 + 120#64) = s.getReg .x1 := by rw [k2 _ (by decide), e.sp]; exact (congrArg s2.getMem (ad8 T.F 120)).trans (by rw [m2, m1, m0, if_pos rfl])
  -- head of the list
  have a5 : s2.getReg .x27 <<< 3 + 0x117ff8#64 = BitVec.ofNat 64 (aHL + 8 * x) := by
    rw [k2 _ (by decide), r27, bv_shl_ofNat_eq _ 3 (by omega) (by omega), show (0x117ff8#64 : Word) = BitVec.ofNat 64 0x117ff8 from rfl, ad8]; congr 1; omega
  have r3 := symRun_reloc mk1 rfl (CodeAt.sub hc.mark 2 7 (by decide)) s2 q2
    (by
      simp only [Result.obligs, mk1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, evL _ 3 (by decide)]; rw [a5, k2 .x2 (by decide), e.sp]
      exact ⟨ok (by omega) (by omega), (ad8 T.F 120).symm ▸ ok (by omega) (by omega)⟩)
  have p3 : mk1.res.pc.eval s2 + (ad b 467 + BitVec.ofNat 64 (4 * 2) - 0x1000#64) = ad (ad b 467) 9 := by dsimp only [mk1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p3] at r3
  have g3 : RegsPreserved [.x1, .x5, .x6, .x14, .x31] s2 (mk1.res.st.toState s2 (ad (ad b 467) 9)) := SymState.regsPreserved rfl s2 _
  have m3 : ∀ a, (mk1.res.st.toState s2 (ad (ad b 467) 9)).getMem a = s2.getMem a := fun a => rfl
  have x1 : (mk1.res.st.toState s2 (ad (ad b 467) 9)).getReg .x1 = s.getReg .x1 := Eq.trans rfl l2
  have x5 : (mk1.res.st.toState s2 (ad (ad b 467) 9)).getReg .x5 = s2.getMem (BitVec.ofNat 64 (aHL + 8 * x)) := by rw [← a5]; rfl
  have x14 : (mk1.res.st.toState s2 (ad (ad b 467) 9)).getReg .x14 = 0#64 - s2.getReg .x14 := rfl
  have x31 : (mk1.res.st.toState s2 (ad (ad b 467) 9)).getReg .x31 = BitVec.ofNat 64 aMK := rfl
  have q3 : (mk1.res.st.toState s2 (ad (ad b 467) 9)).pc = ad (ad b 467) 9 := rfl
  generalize mk1.res.st.toState s2 (ad (ad b 467) 9) = s3 at *
  have o3 : MemEqOutside [(T.F + 120, T.F + 128)] s s3 := fun a ha => (m3 a).trans (o2 a ha)
  have hE : ∀ y < T.F, s3.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun y h1 =>
    o3 _ (fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega)
  -- the loop and the return
  obtain ⟨s4, r4, w4, o4⟩ := markS hc.mark (F := F) (eb := T.eb i) (ny := ny) e8 e0 (by omega) hny hF hri (on := on) l (s := s3) (h := (s.getMem (BitVec.ofNat 64 (aHL + 8 * x))).toNat) (f := f) hl q3
    (by rw [x5, ← m3, hE _ (by omega), BitVec.ofNat_toNat, BitVec.setWidth_eq]) (BitVec.isLt _) (by rw [g3 _ (by decide), x13])
    (by rw [x14, k2 _ (by decide), r14]; cases on <;> rfl) x31 (fun j hj => by unfold lw; rw [hE _ (by omega)]; exact hL j hj)
    (hk.congr fun j hj => hE _ (by have := hl j hj; omega)) (fun j hj => by rw [hE _ (by omega)]; exact hf j hj)
  refine ⟨_, _, _, ?_, ?_, (((r0.trans r1).trans r2).trans r3).trans (r4.run.trans (Steps.of_ret hc.mark 27 rfl s4 r4.pc)), fun j hj => ?_, ?_, fun r hr => ?_, fun a ha => ?_⟩
  · simp only [mk0.res, mk1.res]; omega
  · simp only [mk0.res, mk1.res]; omega
  · rw [MachineState.getMem_setPC]; exact w4 j hj
  · rw [← x1, ← r4.keep .x1]; rfl
  · rw [MachineState.getReg_setPC]
    simp only [leafClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [r4.keep r (by simp [hr])]
    by_cases c : r = .x1
    · rw [c, x1]
    · rw [g3 r (by simp [hr, c]), k2 r (by simp [hr, c])]
  · have a1 := ha (T.F + 120, T.F + 128) (by simp)
    have a2 := ha (aMK, aMK + 8 * ny) (by simp)
    rw [MachineState.getMem_setPC, o4 a (fun r hr => by rw [List.mem_singleton.mp hr]; exact a2), o3 a (fun r hr => by rw [List.mem_singleton.mp hr]; exact a1)]

/-- **`ms_mark` with a4 = 1**: `MS_MARK` gets the known pairs of the left entry `x`. -/
theorem mark_on (hc : SrAt image b) {T : Tab} (h : TabOK T) {s : MachineState} {i x nx ny : Nat} {F : List PEnt} (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 467)
    (hx : x < nx) (hnx : nx ≤ 6144) (r27 : s.getReg .x27 = BitVec.ofNat 64 (x + 1)) (r14 : s.getReg .x14 = 1#64) (hny : ny ≤ 6144) (hF : F.length ≤ 11776)
    (hR : F.length ≤ T.room i) (hri : ∀ e ∈ F, e.ri < ny) (hL : Lws s (T.eb i) F) (hn : (F.map ixs).Nodup) (hI : HlI s F nx 0) (hf : Wds s aMK ny fun _ => 0) :
    ∃ t n k, n ≤ k ∧ k ≤ 18 * (withL F x).length + 20 ∧ Steps image s n k t ∧ Wds t aMK ny (mark F x) ∧ Ret s t leafClob [(T.F + 120, T.F + 128), (aMK, aMK + 8 * ny)] := by
  obtain ⟨t, n, k, h1, h2, h3, h4, h5⟩ := mark_core hc h e hi hA hpc (by omega) r27 (on := true) r14 hny hF hR hri hL (l := withL F x) (fun j hj => (mem_withL.1 hj).1) (wl_zero F x ▸ hI x hx) hf
  exact ⟨t, n, k, h1, h2, h3, fun y hy => (h4 y hy).trans (congrArg _ (mark_loop hn x y)), h5⟩
/-- **`ms_mark` with a4 = 0** clears it again. -/
theorem mark_off (hc : SrAt image b) {T : Tab} (h : TabOK T) {s : MachineState} {i x nx ny : Nat} {F : List PEnt} (e : Env T s) (hi : T.Nd i) (hA : AtN T s i) (hpc : s.pc = ad b 467)
    (hx : x < nx) (hnx : nx ≤ 6144) (r27 : s.getReg .x27 = BitVec.ofNat 64 (x + 1)) (r14 : s.getReg .x14 = 0#64) (hny : ny ≤ 6144) (hF : F.length ≤ 11776)
    (hR : F.length ≤ T.room i) (hri : ∀ e ∈ F, e.ri < ny) (hL : Lws s (T.eb i) F) (hI : HlI s F nx 0) (hf : Wds s aMK ny (mark F x)) :
    ∃ t n k, n ≤ k ∧ k ≤ 18 * (withL F x).length + 20 ∧ Steps image s n k t ∧ Wds t aMK ny (fun _ => 0) ∧ Ret s t leafClob [(T.F + 120, T.F + 128), (aMK, aMK + 8 * ny)] := by
  obtain ⟨t, n, k, h1, h2, h3, h4, h5⟩ := mark_core hc h e hi hA hpc (by omega) r27 (on := false) r14 hny hF hR hri hL (l := withL F x) (fun j hj => (mem_withL.1 hj).1) (wl_zero F x ▸ hI x hx) hf
  exact ⟨t, n, k, h1, h2, h3, fun y hy => (h4 y hy).trans (congrArg _ (unmark_loop F x y)), h5⟩

end Alias29.Images.FieldTree.Sr

end E1SrBatchMark

section E1SrBatchFull

/-! # Tree search, second phase: from `m2_full` to `m2_go`

The complete list `F` of node `i` is done: its length goes to the state, and `MS_HL`, `MS_HN` get its entries by left index. -/

namespace Alias29.Images.FieldTree.Sr

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.Images.Dp Alias29.Images.Startup
open Alias29.Images.Pk (allClob hashBufRange)
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.Dp

set_option maxRecDepth 8000

variable {image : Image} {b : Word}

abbrev fu0.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x8) (.c 6#64))
  let e1 : E := (.bin .add (.reg .x22) e0)
  ⟨⟨{ RegFile.init with r5 := (.bin .add (.bin .sll (.ld e1) (.c 3#64)) (.c 0x118000#64)), r6 := (.c 0x118000#64) }, [(⟨(some (.reg .x24)), 8#64⟩, (.reg .x25))], [.ne ⟨(some e1), 0#64⟩ ⟨(some (.reg .x24)), 8#64⟩, .valid ⟨(some e1), 0#64⟩ 8, .valid ⟨(some (.reg .x24)), 8#64⟩ 8]⟩, (.c 0x101c#64), .fuel, 7, 7⟩
theorem fu0 : (symRun { noAlias := true } (bs 168 7) 0x1000#64 7) = some fu0.res := by rfl
abbrev fu1.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x25) (.c 3#64))
  ⟨⟨{ RegFile.init with r5 := (.reg .x25), r6 := (.bin .add (.reg .x13) (.bin .sll (.bin .add (.bin .sll (.reg .x25) (.c 1#64)) (.reg .x25)) (.c 3#64))), r7 := e0, r30 := (.bin .add e0 (.c 0x172000#64)), r31 := (.c 0x118000#64) }, [], []⟩, (.c 0x1024#64), .fuel, 9, 9⟩
theorem fu1 : (symRun {} (bs 179 9) 0x1000#64 9) = some fu1.res := by rfl

/-- Memory that `m2_full` writes. -/
abbrev fuR (i n : Nat) : List (Nat × Nat) := [(Tab.sa i + 8, Tab.sa i + 16), (aHL, aHL + 8 * 6144), (aHN, aHN + 8 * n)]

/-- **`m2_full` to `m2_go`.** -/
theorem full_spec (hc : SrAt image b) {T : Tab} (h : TabOK T) {s : MachineState} {i nx : Nat} {F : List PEnt} (e : Env T s) (hi : T.Nd i) (hj : i < T.tip0) (hA : AtS T s i F.length)
    (hpc : s.pc = ad b 168) (hx : s.getMem (BitVec.ofNat 64 (Tab.sa (2 * i))) = BitVec.ofNat 64 nx) (hnx : nx ≤ 6144) (hF : F.length ≤ 11776) (hR : F.length ≤ T.room i)
    (hli : ∀ e ∈ F, e.li < nx) (hL : Lws s (T.eb i) F) :
    ∃ t n k, n ≤ k ∧ k ≤ 3 * nx + 12 * F.length + 29 ∧ Steps image s n k t ∧ t.pc = ad b 200 ∧ HlI t F nx 0 ∧
      t.getMem (BitVec.ofNat 64 (Tab.sa i + 8)) = BitVec.ofNat 64 F.length ∧ RegsPreserved (.x1 :: leafClob) s t ∧ MemEqOutside (fuR i F.length) s t := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have q1 : aHL = 0x118000 := rfl
  have q3 : aHN = 0x172000 := rfl
  have t0 := h.tip0
  have i2 := hi.1
  obtain ⟨-, e8, e0, e1⟩ := h.eb i hi
  obtain ⟨hN, r24, r25⟩ := hA
  have sai : Tab.sa i = 0x110000 + 32 * i := rfl
  have sai2 : Tab.sa (2 * i) = 0x110000 + 64 * i := by unfold Tab.sa; ring
  have b1 : s.getReg .x22 + s.getReg .x8 <<< 6 = BitVec.ofNat 64 (Tab.sa (2 * i)) := by
    rw [e.s6, hN.1, bv_shl_ofNat_eq _ 6 (by omega) (by omega), ad8, sai2]; congr 2; ring
  have b2 : s.getReg .x24 + 8#64 = BitVec.ofNat 64 (Tab.sa i + 8) := by rw [r24]; exact ad8 _ 8
  -- the length, and the bound of `m2_zhl`
  have r0 := symRun_reloc fu0 rfl (CodeAt.sub hc.search 168 7 (by decide)) s hpc
    (by
      simp only [Result.obligs, fu0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, evA, evL _ 6 (by decide), BitVec.add_zero]; rw [b1, b2]
      exact ⟨ne' (by omega) (by omega) (by omega), ok (by omega) (by omega), ok (by omega) (by omega)⟩)
  have p0 : fu0.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 168) - 0x1000#64) = ad b 175 := by dsimp only [fu0.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p0] at r0
  have g0 : RegsPreserved [.x5, .x6] s (fu0.res.st.toState s (ad b 175)) := SymState.regsPreserved rfl s _
  have m0 : ∀ a, (fu0.res.st.toState s (ad b 175)).getMem a = if a = BitVec.ofNat 64 (Tab.sa i + 8) then BitVec.ofNat 64 F.length else s.getMem a := fun a => by
    rw [← b2, ← r25]; rfl
  have x5 : (fu0.res.st.toState s (ad b 175)).getReg .x5 = BitVec.ofNat 64 (aHL + 8 * nx) := by
    have : (fu0.res.st.toState s (ad b 175)).getReg .x5 = s.getMem (s.getReg .x22 + s.getReg .x8 <<< 6) <<< 3 + 0x118000#64 := rfl
    rw [this, b1, hx, bv_shl_ofNat_eq _ 3 (by omega) (by omega), show (0x118000#64 : Word) = BitVec.ofNat 64 0x118000 from rfl, ad8]; congr 1; omega
  have x6 : (fu0.res.st.toState s (ad b 175)).getReg .x6 = BitVec.ofNat 64 aHL := rfl
  have q0 : (fu0.res.st.toState s (ad b 175)).pc = ad b 175 := rfl
  generalize fu0.res.st.toState s (ad b 175) = s0 at *
  have o0 : MemEqOutside (fuR i F.length) s s0 := fun a ha => by
    rw [m0, if_neg]; rintro rfl; have := ha (Tab.sa i + 8, Tab.sa i + 16) (by simp); rw [tn (by omega)] at this; dsimp only at this; omega
  -- clear the heads
  obtain ⟨s1, h1, w1, o1⟩ := zhlS hc.search (nx - 1) (a := aHL) (e := aHL + 8 * nx) q0 x6 x5 (by omega) (by omega) (by omega)
  have o1' : MemEqOutside (fuR i F.length) s s1 := o0.trans fun a ha => o1 a fun r hr => by
    have := ha (aHL, aHL + 8 * 6144) (by simp); rw [List.mem_singleton.mp hr]; dsimp only at this ⊢; omega
  -- ms_base
  obtain ⟨s2, r2, p2, ra2, g2, m2⟩ := callS (i := 178) hc.search rfl rfl s1 h1.pc
  have k2 : ∀ r ∉ [Reg.x1, .x5, .x6], s2.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g2 r (by simp [hr]), h1.keep r (by simp [hr]), g0 r (by simp [hr])]
  have far : ∀ {u : MachineState}, MemEqOutside (fuR i F.length) s u → ∀ y ≤ MEMORY_BYTES, (y < 0x110000 ∨ 0x190000 ≤ y) → u.getMem (BitVec.ofNat 64 y) = s.getMem (BitVec.ofNat 64 y) := fun hu y h1 h2 =>
    hu _ fun r hr => by
      simp only [fuR, List.mem_cons, List.not_mem_nil, or_false] at hr
      rw [tn h1]; rcases hr with rfl | rfl | rfl <;> dsimp only <;> omega
  have o2 : MemEqOutside (fuR i F.length) s s2 := fun a ha => (m2 a).trans (o1' a ha)
  have w2 : ∀ k < 8, s2.getMem (BitVec.ofNat 64 (T.row i + 8 * k)) = T.w i.log2 k := fun k hk => by
    have h1 := log2_lt h hi
    have h2 := h.tb
    have h3 := (h.tbo (T.row i + 8 * k) (by unfold Tab.row; omega) (by unfold Tab.row; omega)).2
    rw [far o2 _ (by unfold Tab.row; omega) (by omega)]
    exact rowW h e hi hk
  have p2' : s2.pc = ad b 361 := by rw [p2]; unfold ad; rw [BitVec.add_assoc]; rfl
  obtain ⟨s3, r3, x13, p3, g3, m3⟩ := base_core hc h hi (w2 0 (by omega)) (w2 1 (by omega)) ⟨(k2 _ (by decide)).trans hN.1, (k2 _ (by decide)).trans hN.2⟩ p2'
  rw [ra2, adEven hc.search] at p3
  have k3 : ∀ r ∉ [Reg.x1, .x5, .x6, .x13], s3.getReg r = s.getReg r := fun r hr => by
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [g3 r (by simp [hr]), k2 r (by simp [hr])]
  -- registers of `m2_hl`
  have r4 := symRun_reloc fu1 rfl (CodeAt.sub hc.search 179 9 (by decide)) s3 p3 (by trivial)
  have p4 : fu1.res.pc.eval s3 + (b + BitVec.ofNat 64 (4 * 179) - 0x1000#64) = ad b 188 := by dsimp only [fu1.res, E.eval]; exact bv_reloc_off _ _ _ _ rfl
  rw [p4] at r4
  have g4 : RegsPreserved [.x5, .x6, .x7, .x30, .x31] s3 (fu1.res.st.toState s3 (ad b 188)) := SymState.regsPreserved rfl s3 _
  have m4 : ∀ a, (fu1.res.st.toState s3 (ad b 188)).getMem a = s3.getMem a := fun a => rfl
  have n25 : s3.getReg .x25 = BitVec.ofNat 64 F.length := (k3 _ (by decide)).trans r25
  have y5 : (fu1.res.st.toState s3 (ad b 188)).getReg .x5 = BitVec.ofNat 64 F.length := n25
  have y6 : (fu1.res.st.toState s3 (ad b 188)).getReg .x6 = BitVec.ofNat 64 (T.eb i + 24 * F.length) := by
    have : (fu1.res.st.toState s3 (ad b 188)).getReg .x6 = s3.getReg .x13 + (s3.getReg .x25 <<< 1 + s3.getReg .x25) <<< 3 := rfl
    rw [this, x13, n25, bv_shl_ofNat_eq _ 1 (by omega) (by omega), ad8, bv_shl_ofNat_eq _ 3 (by omega) (by omega), ad8]; congr 1; ring
  have y30 : (fu1.res.st.toState s3 (ad b 188)).getReg .x30 = BitVec.ofNat 64 (aHN + 8 * F.length) := by
    have : (fu1.res.st.toState s3 (ad b 188)).getReg .x30 = s3.getReg .x25 <<< 3 + 0x172000#64 := rfl
    rw [this, n25, bv_shl_ofNat_eq _ 3 (by omega) (by omega), show (0x172000#64 : Word) = BitVec.ofNat 64 0x172000 from rfl, ad8]; congr 1; omega
  have y31 : (fu1.res.st.toState s3 (ad b 188)).getReg .x31 = BitVec.ofNat 64 aHL := rfl
  have q4 : (fu1.res.st.toState s3 (ad b 188)).pc = ad b 188 := rfl
  generalize fu1.res.st.toState s3 (ad b 188) = s4 at *
  have e4 : ∀ a, s4.getMem a = s1.getMem a := fun a => (m4 a).trans ((m3 a).trans (m2 a))
  have o4 : MemEqOutside (fuR i F.length) s s4 := fun a ha => (e4 a).trans (o1' a ha)
  -- the loop
  obtain ⟨t, h5, hI, o5⟩ := hlS hc.search (F := F) (eb := T.eb i) (nx := nx) e8 e0 (by omega) hnx hF hli F.length (s := s4) le_rfl q4 y5 y6 y30 y31
    (fun j hj => by unfold lw; rw [far o4 _ (by omega) (by omega)]; exact hL j hj)
    (fun x hx => by rw [wl_end, e4, w1 x (by omega)]; rfl)
  refine ⟨t, _, _, ?_, ?_, ((((r0.trans h1.run).trans r2).trans r3).trans r4).trans h5.run, h5.pc, hI, ?_, fun r hr => ?_, o4.trans fun a ha => o5 a fun r hr => ?_⟩
  · simp only [fu0.res, fu1.res]; omega
  · simp only [fu0.res, fu1.res]; omega
  · rw [o5 _ fun r hr => by rw [tn (by omega)]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl <;> dsimp only <;> omega, e4,
      o1 _ fun r hr => by rw [List.mem_singleton.mp hr, tn (by omega)]; dsimp only; omega, m0, if_pos rfl]
  · simp only [leafClob, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rw [h5.keep r (by simp [hr]), g4 r (by simp [hr]), k3 r (by simp [hr])]
  · have a1 := ha (aHL, aHL + 8 * 6144) (by simp)
    have a2 := ha (aHN, aHN + 8 * F.length) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    dsimp only at a1 a2
    rcases hr with rfl | rfl <;> dsimp only <;> omega

end Alias29.Images.FieldTree.Sr

end E1SrBatchFull

section E1SrBatchPairs

/-! # Tree search, second phase: the lazy phase leaves different index pairs, on every path

`Pd` is the part of the start state of the second phase that `LazyAt` and `Even` do not say. -/

namespace Alias29.Images.FieldTree.Sr

open ShrincsGolf OracleComp OracleSpec
open Alias29.Images.FieldTree.Sr ShrincsGolfCandidate.S2795.Machine.Base

/-- In every node the entries and the waiting pairs have different index pairs, all found before the half-step that comes next. -/
def Pd : Tr → PSt → Prop
  | .tip _, .tip _ => True
  | .join _ n tl tr, .join es l r s q => MoreI n l.es.length r.es.length es s q ∧ Pd tl l ∧ Pd tr r
  | _, _ => False

theorem pd_init : ∀ t, Pd t (PSt.init t)
  | .tip _ => trivial
  | .join _ n l r => ⟨MoreI.init n _ _, pd_init l, pd_init r⟩

/-- A child that makes one more entry keeps `Pd` and does not shrink. -/
def NxD (t : Tr) (nx : PSt → OracleComp HashSpec (Bool × PSt)) : Prop := ∀ st, Pd t st → PathInv (fun y => Pd t y.2 ∧ st.es.length ≤ y.2.es.length) (nx st)

/-- `Pd` of a half-built node with the entries `es`. -/
structure HD (tl tr : Tr) (n : Nat) (es : List PEnt) (h : HalfP) : Prop where
  m : MoreI n h.l.es.length h.r.es.length es h.s h.q
  l : Pd tl h.l
  r : Pd tr h.r

theorem fill_pd {b n : Nat} {tl tr : Tr} {es : List PEnt} {nl nr : PSt → OracleComp HashSpec (Bool × PSt)} (hl : NxD tl nl) (hr : NxD tr nr) : ∀ (f : Nat) (h : HalfP), HD tl tr n es h →
    PathInv (fun y => HD tl tr n es y.2) (fillP b nl nr f h)
  | 0, _, w => w
  | f + 1, h, w => by
    rw [fillP]
    split_ifs with h1 h2
    · exact w
    · have hq : h.q = [] := by simpa using h1
      refine PathInv.bind (hl h.l w.l) fun y hy => ?_
      obtain ⟨ok, l'⟩ := y
      dsimp only at hy ⊢
      have m := w.m.mono hy.2 le_rfl
      split_ifs
      · exact fill_pd hl hr f _ ⟨(hq ▸ m).read, hy.1, w.r⟩
      · exact ⟨m, hy.1, w.r⟩
    · have hq : h.q = [] := by simpa using h1
      refine PathInv.bind (hr h.r w.r) fun y hy => ?_
      obtain ⟨ok, r'⟩ := y
      dsimp only at hy ⊢
      have m := w.m.mono le_rfl hy.2
      split_ifs
      · exact fill_pd hl hr f _ ⟨(hq ▸ m).read, w.l, hy.1⟩
      · exact ⟨m, w.l, hy.1⟩

theorem next_pd (c : Ctx) : ∀ (t : Tr) (k i : Nat), NxD t (nextP c t k i)
  | .tip r, k, i, .tip es, w => by
    rw [nextP]
    split_ifs with h
    · exact PathInv.bind (P := fun _ => True) (fun _ => trivial) fun e _ => ⟨trivial, by simp [PSt.es]⟩
    · exact ⟨w, le_rfl⟩
  | .join b n tl tr, k, i, .join es l r s q, w => by
    rw [nextP]
    split_ifs with h
    · refine PathInv.bind (fill_pd (next_pd c tl _ _) (next_pd c tr _ _) _ ⟨l, r, s, q⟩ ⟨w.1, w.2.1, w.2.2⟩) fun y hy => ?_
      obtain ⟨ok, hh⟩ := y
      dsimp only at hy ⊢
      split
      · rename_i p q' hq
        refine PathInv.bind (P := fun e : PEnt => ixs e = p) (fun a => rfl) fun e he => ?_
        exact ⟨⟨(hq ▸ hy.m).ask h he, hy.l, hy.r⟩, by simp [PSt.es]⟩
      · exact ⟨⟨hy.m, hy.l, hy.r⟩, le_rfl⟩
    · exact ⟨w, le_rfl⟩
  | .tip _, _, _, .join .., w => w.elim
  | .join .., _, _, .tip _, w => w.elim

/-- **The first phase from empty lists, at the root.** -/
theorem top_pd (c : Ctx) (β n f : Nat) (tl tr : Tr) (k kl kr : Nat) :
    PathInv (fun y => Pd (.join β n tl tr) (.join [] y.2.l y.2.r y.2.s y.2.q)) (fillP β (nextP c tl k kl) (nextP c tr k kr) f ⟨PSt.init tl, PSt.init tr, 0, []⟩) :=
  PathInv.mono (fill_pd (n := n) (es := []) (next_pd c tl k kl) (next_pd c tr k kr) f _ ⟨MoreI.init _ _ _, pd_init tl, pd_init tr⟩) fun _ h => ⟨h.m, h.l, h.r⟩

end Alias29.Images.FieldTree.Sr

end E1SrBatchPairs


