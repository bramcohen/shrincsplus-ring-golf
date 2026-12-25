import Alias29JointPhase
import Alias29JointJoin
import Alias29JointContract
/- Adapted from 2756 Match search routines and S2795 word helpers. -/
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace Alias29.Images.FieldTree.Sr.UO

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Pre (htCarryT)
open Pk (allClob)
open Startup ShrincsGolfCandidate.S2795.Wire Alias29.Images.FieldTree.Sr
open Alias29.Images.FieldTree.Sr
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base Alias29.Images.FieldTree Alias29.Images.Dp
open Alias29.Images.FieldTree Alias29.Images.FieldTree.Sr.Z Alias29.Images.FieldTree.Sr.Top

set_option maxRecDepth 8000
open Alias29.Images.Tree (htHeight htN)

/-- The program in the sign image. -/
local notation "bS" => Sign.PC_CODE_ms_search

/-! ### Memory -/

/-- All that the search writes after its entry. -/
abbrev RU (T : Tab) : List (Nat × Nat) :=
  [(0x1000, 0x1060), (0x1260, 0x1310), (UB, UB + 0xb8), (T.hp + 64, T.hp + 64 * T.tip0), (0x110000, srTabHi), (T.F - 48, T.F), (T.F + 112, T.F + 144)]

theorem Amt.go {image : Image} {α : Type} {s t : MachineState} {n cyc k1 : Nat} {i : OracleComp HashSpec α} {K : Nat} {Q : MachineState → α → Nat → Prop} (hs : Steps image s n cyc t) (h1 : n ≤ k1) (h2 : cyc ≤ k1)
    (h3 : k1 ≤ K) (h : Amt image t i (K - k1) fun u a _ m => Q u a m) : Amt image s i K fun u a _ m => Q u a m :=
  (Amt.steps hs h1 h2 h).mono (by omega) fun _ _ _ _ _ h => h

variable {T : Tab} {U : Up} {c : Ctx} {β N k : Nat} {tl tr : Tr}

/-- One call of the search. -/
structure GJ (T : Tab) (U : Up) (c : Ctx) (β N k : Nat) (tl tr : Tr) : Prop where
  g : GU T U
  lim : Lim T
  h4 : 4 ≤ T.tip0
  f : Fits T c (.join β N tl tr) 1 k 0
  ask : ∀ v w, c.ask k 0 0 v w = wireHWots U.y U.tree U.lf 0 v w
  fl : T.w 0 3 = 1#64

theorem wr_RU {s t : MachineState} (h : MemEqOutside (Wr T) s t) : MemEqOutside (RU T) s t := fun a ha => h a fun r hr => ha r (by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢; tauto)
theorem mv_RU {s t : MachineState} (h : MemEqOutside [(UB + 144, UB + 152)] s t) : MemEqOutside (RU T) s t := out_sub h (by simp)
theorem pk_RU {s t : MachineState} (h : MemEqOutside (pkW T) s t) : MemEqOutside (RU T) s t := out_sub h (by simp)
theorem u1_RU (J : GJ T U c β N k tl tr) {s t : MachineState} (h : MemEqOutside (u1R T) s t) : MemEqOutside (RU T) s t := out_sub h (by
  have h4 := J.h4; have hE : 0x200000 ≤ srTabHi := J.g.nums.2.2.2.2.1
  have hs : Tab.sa 1 = 0x110020 := rfl
  simp only [u1R, List.forall_mem_cons, List.exists_mem_cons_iff, List.not_mem_nil, false_implies, implies_true, and_true, false_and, exists_false, or_false]; omega)
theorem u2_RU (J : GJ T U c β N k tl tr) {s t : MachineState} (h : MemEqOutside (u2R T) s t) : MemEqOutside (RU T) s t := out_sub h (by
  have h4 := J.h4
  simp only [u2R, List.forall_mem_cons, List.exists_mem_cons_iff, List.not_mem_nil, false_implies, implies_true, and_true, false_and, exists_false, or_false]; omega)

/-- `UFix` needs only these words. -/
theorem fixK (J : GJ T U c β N k tl tr) {s t : MachineState} (h : ∀ n, (UB ≤ n ∧ n < UB + 112 ∨ 0x10000 ≤ n ∧ n < 0x110000 ∨ T.F + 144 ≤ n ∧ n < 2 ^ 24) → gm t n = gm s n) (fx : UFix U s) : UFix U t := by
  have h1 := J.g.nums; have h2 := J.g.F2; have hy := J.g.up.y
  refine ⟨(h _ (by omega)).trans fx.hd, (h _ (by omega)).trans fx.tree, (h _ (by omega)).trans fx.z6, (h _ (by omega)).trans fx.z7, (h _ (by omega)).trans fx.cr, (h _ (by omega)).trans fx.m, ?_, ?_⟩
  · intro i hi; rw [← fx.mt i hi, ← BitVec.ofNat_add]; exact h _ (by omega)
  · intro r hr x hx
    have h1 : dpA U.y ≤ 0x40000 ∧ 0x10000 ≤ dpA U.y := by unfold dpA; split <;> decide
    have h2 := (numU hy.2).2.2.2.2.2.2.2.2
    rw [← fx.dp r hr x hx]; exact h _ (by omega)

/-- What the search machine does not write. -/
theorem wr_keep (J : GJ T U c β N k tl tr) {s t : MachineState} (h : MemEqOutside (Wr T) s t) (n : Nat) (hn : 0x1060 ≤ n ∧ n < 0x110000 ∨ T.F ≤ n ∧ n < T.F + 112 ∨ T.F + 144 ≤ n ∧ n < 2 ^ 24) : gm t n = gm s n := by
  have hF := J.g.ok.F
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  exact out_at h (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega)
theorem mv_keep {s t : MachineState} (h : MemEqOutside [(UB + 144, UB + 152)] s t) (n : Nat) (hn : n < UB + 144 ∨ UB + 152 ≤ n ∧ n < 2 ^ 24) : gm t n = gm s n := by
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have hB : UB = 0x4900 := rfl
  exact out_at h (by omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega)

theorem Mv.env (J : GJ T U c β N k tl tr) {p : Nat} {s t : MachineState} (m : Mv p s t) (E : Env T s) : Env T t := by
  have h1 := J.g.nums; have h2 := J.g.hp; have h3 := J.g.F; have h4 := J.g.tb
  have hB : UB = 0x4900 := rfl
  refine Env.out E J.g.ok (fun q hq => m.regs q (by revert q; decide)) m.mem ?_ ?_ <;> simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq] <;> omega

theorem Mv.all {p : Nat} {s t : MachineState} (m : Mv p s t) : RegsPreserved allClob s t := m.regs.mono (by decide)

theorem digs_keep {rs : List (Nat × Nat)} {s t : MachineState} {ds : List Nat} {y : Nat} (hy : y < 4) (h : MemEqOutside rs s t) (hd : ∀ r ∈ rs, r.2 ≤ 0x1260 ∨ 0x1310 ≤ r.1) (w : WDigs s ds (htL y)) : WDigs t ds (htL y) := fun i hi => by
  have hL : ∀ y < 4, htL y ≤ 22 := by decide
  have := hL y hy
  refine (h _ fun r hr => ?_).trans (w i hi)
  have e : (ADDR_WOTS_DIGS + BitVec.ofNat 64 (8 * i)).toNat = 0x1260 + 8 * i := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp; omega
  rw [e]; have := hd r hr; omega

/-! ### The end -/

structure FinU (T : Tab) (U : Up) (tl tr : Tr) (s u : MachineState) (y : Option ((VT × VT) × BitVec 256)) : Prop where
  pc : u.pc = ad bS 346
  sp : u.getReg .x2 = BitVec.ofNat 64 T.F
  regs : RegsPreserved allClob s u
  mem : MemEqOutside (RU T) s u
  res : match y with
    | none => u.getReg .x10 = 0#64
    | some (p, a) => u.getReg .x10 = 1#64 ∧ (Fit tl p.1 ∧ Fit tr p.2) ∧ VTAt u (BitVec.ofNat 64 T.hp) p.1 2 ∧ VTAt u (BitVec.ofNat 64 T.hp) p.2 3 ∧ ∃ ds, decodeHWotsTarget U.y U.cr a = some ds ∧ WDigs u ds (htL U.y)

theorem FinU.of {s t u : MachineState} {y : Option ((VT × VT) × BitVec 256)} (h : FinU T U tl tr t u y) (r : RegsPreserved allClob s t) (m : MemEqOutside (RU T) s t) : FinU T U tl tr s u y :=
  ⟨h.pc, h.sp, r.trans h.regs (fun _ h => h) (fun _ h => h), m.trans h.mem, h.res⟩

theorem sp_keep {s t : MachineState} (h : RegsPreserved allClob s t) : t.getReg .x2 = s.getReg .x2 := h _ (by decide)

/-- `u_fail` to the end. -/
theorem failS {s : MachineState} (hpc : s.pc = ufP) (sp : s.getReg .x2 = BitVec.ofNat 64 T.F) : ∃ u, Steps Sign.image s 2 2 u ∧ FinU T U tl tr s u none := by
  obtain ⟨t, p, e, q, r, m⟩ := fail_run s hpc
  exact ⟨t, q, p, (r _ (by decide)).trans sp, r.mono (by decide), fun a _ => m a, e⟩

/-- The chosen tree, from word 82 with state 1. -/
theorem pickU (J : GJ T U c β N k tl tr) {l r : PSt} {x1 x2 : Nat} {a : BitVec 256} {ds : List Nat} {s : MachineState} (hpc : s.pc = ad bS 82) (f : Flg T s) (w : ub s 144 = 1#64) (P : PSrc T c tl tr (k - 1) l r x1 x2 s)
    (w1 : gm s (T.hp + 88) = BitVec.ofNat 64 x1) (w2 : gm s (T.hp + 120) = BitVec.ofNat 64 x2) (hd : decodeHWotsTarget U.y U.cr a = some ds) (hw : WDigs s ds (htL U.y)) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 74 * T.tip0 ∧ Steps Sign.image s n' k' u ∧ FinU T U tl tr s u (some ((l.pick x1, r.pick x2), a)) := by
  have h1 := J.g.nums; have h2 := J.g.hp; have h4 := J.h4
  have hB : UB = 0x4900 := rfl
  obtain ⟨t, m, e9⟩ := (mvClean J.g.ok f hpc).1 w
  obtain ⟨k0, hk0, q0⟩ := m.run
  have E := m.env J f.env
  obtain ⟨u, n', k', b1, b2, b3, b4, b5, b6, b7, b8, b9, b10⟩ := pickS1 srAtU J.g.ok J.g.tb (PSrc.out J.g.ok P m.mem (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega)) E e9 ((mv_keep m.mem _ (by omega)).trans w1) ((mv_keep m.mem _ (by omega)).trans w2) m.pc
  refine ⟨u, _, _, ?_, ?_, q0.trans b3, b4, b5.trans E.sp, m.all.trans b7 (fun _ h => h) (fun _ h => h), (mv_RU m.mem).trans (pk_RU b8), b6, ⟨P.wl.pick P.h1, P.wr.pick P.h2⟩, b9, b10, ds, hd, ?_⟩
  · omega
  · omega
  · exact digs_keep J.g.up.y.2 b8 (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]; omega) (digs_keep J.g.up.y.2 m.mem (by simp) hw)

/-! ### The twin check (69 to 82 or 116) -/

theorem chkS (J : GJ T U c β N k tl tr) {l r : PSt} {st : Nat} {q : List (Nat × Nat)} {s : MachineState} (hpc : s.pc = ad bS 69) (E : Env T s) (e9 : s.getReg .x9 = BitVec.ofNat 64 T.tb)
    (la : LazyAt T s (.join β N tl tr) 1 0 (.join [] l r st q)) (el : Even tl l) (er : Even tr r) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 2 + twC T (2 * T.tip0 - 2) 2 ∧ Steps Sign.image s n' k' u ∧ Env T u ∧ LazyAt T u (.join β N tl tr) 1 0 (.join [] l r st q) ∧ RegsPreserved allClob s u ∧ MemEqOutside (Wr T) s u ∧ Top.KM s u ∧
      (u.pc = ad bS 82 ∧ (l.twins || r.twins) = false ∨ u.pc = ad bS 116 ∧ (l.twins || r.twins) = true) := by
  have h4 := J.h4
  have f := J.f
  have fl := f.2.2.2.2.2.1
  have fr := f.2.2.2.2.2.2
  obtain ⟨s1, h1, a8, a27, m1⟩ := tF2 srAtU.search s hpc
  have E1 : Env T s1 := Env.out (rs := []) E J.g.ok (fun q hq => h1.regs q (by revert q; decide)) (fun a _ => m1 a) (by simp) (by simp)
  have la1 : LazyAt T s1 (.join β N tl tr) 1 0 (.join [] l r st q) := LazyAt.frameZ J.g.ok f le_rfl (fun _ _ _ _ _ => m1 _) la
  have sm : Small T (.join [] l r st q) := fun j es hj j1 => by
    rcases hj with ⟨rfl, -⟩ | h | h
    · exact absurd rfl j1
    · exact small_of fl (by decide) el h
    · exact small_of fr (by decide) er h
  obtain ⟨u, n', k', b1, b2, b3, E2, la2, g2, ⟨o2, km⟩, res⟩ := twS srAtU J.g.ok J.lim f sm (2 * T.tip0 - 3) (i := 2) (by omega) le_rfl E1 la1 ⟨a8, (h1.keep .x9).trans e9, a27⟩ h1.pc
  rw [show 2 * T.tip0 - 3 + 1 = 2 * T.tip0 - 2 by omega] at b2
  have tw : (l.twins || r.twins) = false ↔ ∀ j es, AtE (.join [] l r st q) 1 j es → j ≠ 1 → (es.map PEnt.v).Nodup := by
    rw [Bool.or_eq_false_iff, twins_iff l 2, twins_iff r 3]
    constructor
    · rintro ⟨x1, x2⟩ j es (⟨rfl, -⟩ | h | h) j1
      exacts [absurd rfl j1, x1 j es h, x2 j es h]
    · refine fun x => ⟨fun j es h => x j es (.inr (.inl h)) ?_, fun j es h => x j es (.inr (.inr h)) ?_⟩
      · have := (AtE.nd fl la.2.2.2.2.2.1 h).1; omega
      · have := (AtE.nd fr la.2.2.2.2.2.2 h).1; omega
  refine ⟨u, _, _, by omega, by omega, h1.run.trans b3, E2, la2, h1.regs.trans g2 (by decide) (by decide), fun a ha => (o2 a ha).trans (m1 a), fun a x1 x2 => (km a x1 x2).trans (m1 _), ?_⟩
  rcases res with ⟨pu, nd⟩ | ⟨pu, j, es, j1, hj, nd⟩
  · exact .inl ⟨pu, tw.2 fun j es hj j1 => by obtain ⟨x1, x2, -⟩ := AtE.nd f la hj; exact nd j (by omega) x2 es hj⟩
  · refine .inr ⟨pu, ?_⟩
    by_contra h
    exact nd (tw.1 (by simpa using h) j es hj j1)

/-- An accepted pair of the first phase, from word 69 with state 1. -/
theorem accS (J : GJ T U c β N k tl tr) {l r : PSt} {st : Nat} {q : List (Nat × Nat)} {p : Nat × Nat} {a : BitVec 256} {ds : List Nat} {s : MachineState} (hpc : s.pc = ad bS 69) (f : Flg T s)
    (e9 : s.getReg .x9 = BitVec.ofNat 64 T.tb) (la : LazyAt T s (.join β N tl tr) 1 0 (.join [] l r st q)) (el : Even tl l) (er : Even tr r) (wl : Wf tl l) (wr : Wf tr r) (hp : p ∈ q) (w : ub s 144 = 1#64)
    (w1 : gm s (T.hp + 88) = BitVec.ofNat 64 p.1) (w2 : gm s (T.hp + 120) = BitVec.ofNat 64 p.2) (hd : decodeHWotsTarget U.y U.cr a = some ds) (hw : WDigs s ds (htL U.y)) :
    ∃ u n' k', n' ≤ k' ∧ k' ≤ 2 + twC T (2 * T.tip0 - 2) 2 + 74 * T.tip0 ∧ Steps Sign.image s n' k' u ∧ FinU T U tl tr s u (if l.twins || r.twins then none else some ((l.pick p.1, r.pick p.2), a)) := by
  have h1 := J.g.nums; have h2 := J.g.hp; have h3 := J.g.F; have h4 := J.h4
  have hB : UB = 0x4900 := rfl
  obtain ⟨t, n1, k1, b1, b2, b3, E, la2, g, o, -, res⟩ := chkS J hpc f.env e9 la el er
  have F : Flg T t := ⟨E, (wr_keep J o _ (by omega)).trans f.tb, f.fl⟩
  have w' : ub t 144 = 1#64 := (wr_keep J o _ (by omega)).trans w
  rcases res with ⟨pc, tw⟩ | ⟨pc, tw⟩
  · obtain ⟨-, -, -, -, l5, l6, l7⟩ := la2
    obtain ⟨p1, p2⟩ := l5 p hp
    obtain ⟨u, n', k', c1, c2, c3, c4⟩ := pickU J pc F w' ⟨J.f.2.2.2.2.2.1, J.f.2.2.2.2.2.2, wl, wr, p1, p2, LazyAt.ent l6, LazyAt.ent l7⟩ ((wr_keep J o _ (by omega)).trans w1) ((wr_keep J o _ (by omega)).trans w2) hd
      (digs_keep J.g.up.y.2 o (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]; omega) hw)
    rw [tw]
    exact ⟨u, _, _, by omega, by omega, b3.trans c3, c4.of g (wr_RU o)⟩
  · obtain ⟨u, m, e⟩ := (mvStop J.g.ok F pc).2 (by rw [w']; decide)
    obtain ⟨k0, hk0, q0⟩ := m.run
    rw [tw]
    exact ⟨u, _, _, by omega, by omega, b3.trans q0, (⟨m.pc, (m.env J E).sp, m.all, mv_RU m.mem, e⟩ : FinU T U tl tr t u none).of g (wr_RU o)⟩

/-! ### The second phase -/

theorem mark_keep {s t : MachineState} (h : ∀ n, 0x124000 ≤ n → n < 0x130000 → gm t n = gm s n) (m : MarkZ s) : MarkZ t := fun i hi =>
  (h _ (by simp only [aMK]; omega) (by simp only [aMK]; omega)).trans (m i hi)

/-- Own cycles of `restUP`. -/
def restC (T : Tab) (tl tr : Tr) (l r : PSt) (n j m : Nat) : Nat :=
  (Wk.wT 206 T tl 2 - 206 * tot l) + (Wk.wT 206 T tr 3 - 206 * tot r) + twC T (2 * T.tip0 - 2) 2 + 74 * T.tip0 + 30 * tl.cap + 10 * m + cW1 * (j + 1) + 60 * n + 220

/-- The last step of `restUP`. -/
def lastU (l r : PSt) : Option ((Nat × Nat) × BitVec 256) ⊕ (Nat × Nat) → OracleComp HashSpec (Option ((VT × VT) × BitVec 256))
  | .inl (some (p, a)) => pure (some ((l.pick p.1, r.pick p.2), a))
  | _ => pure none

theorem restUP_eq (A : Judge) {n j : Nat} {h : HalfP} (tw : (h.l.twins || h.r.twins) = false) : restUP c A β tl tr k n j h = (do
      let (l', _, ul) ← batchP c tl (k - 1) 0 h.l
      let (r', _, ur) ← batchP c tr (k - 1) 1 h.r
      pure (l', ul, r', ur)) >>= fun y => offP c A k y.1 y.2.2.1 ((pairsP β y.1 y.2.2.1 y.2.1 y.2.2.2).filter (newI h.s)) n j >>= lastU y.1 y.2.2.1 := by
  rw [restUP, if_neg (by rw [tw]; decide)]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun x => bind_congr fun z => bind_congr fun y => ?_
  rcases y with (_ | ⟨p, a⟩) | y <;> rfl

theorem restS (J : GJ T U c β N k tl tr) (h2 : U2Spec Sign.image bS Sign.PC_CODE_u2_root ufP) {h : HalfP} {n j : Nat} {s : MachineState} (hpc : s.pc = ad bS 116) (E : Env T s) (H : HalfOK T β N tl tr 1 0 [] h s)
    (u : UAt T U n j s) (mz : MarkZ s) (wl : Wf tl h.l) (wr : Wf tr h.r) (pl : Pd tl h.l) (pr : Pd tr h.r) (n1 : 1 ≤ n) (n2 : n < 2 ^ 32) (j2 : j < 2 ^ 32) :
    Amt Sign.image s (restUP c (accU (skipOK U.y) U.y U.cr) β tl tr k n j h) (restC T tl tr h.l h.r n j (mH β h)) fun v y _ m =>
      FinU T U tl tr s v y ∧ m + tot h.l + tot h.r ≤ tl.hardAt + tr.hardAt + n := by
  have g1 := J.g.nums; have g2 := J.g.hp; have g3 := J.g.F; have g4 := J.h4; have g5 := J.g.tb
  have hB : UB = 0x4900 := rfl
  have hT := J.g.ok
  obtain ⟨-, -, -, fb, fc, fl, fr⟩ := J.f
  have t1 := tot_hard H.el
  have t2 := tot_hard H.er
  have nd2 : T.Nd 2 := ⟨le_rfl, by omega⟩
  have nd3 : T.Nd 3 := ⟨by decide, by omega⟩
  obtain ⟨s1, m1, e1, w1⟩ := (mvStop hT ⟨E, u.tb, J.fl⟩ hpc).1 u.w
  obtain ⟨k1, hk1, q1⟩ := m1.run
  have E1 := m1.env J E
  have L1 : LazyAt T s1 (.join β N tl tr) 1 0 (.join [] h.l h.r h.s h.q) := LazyAt.frameZ hT J.f le_rfl (fun j _ hj a ha => mv_keep m1.mem a (by
    have := Own.rangeZ hT hj ha; have := hT.F; have hM : MEMORY_BYTES = 2 ^ 24 := rfl; omega)) H.lazy
  obtain ⟨s2, n', k2, b1, b2, q2, E2, L2, r2, o2, km, res⟩ := chkS J m1.pc E1 e1 L1 H.el H.er
  have F2 : Flg T s2 := ⟨E2, (wr_keep J o2 _ (by omega)).trans ((mv_keep m1.mem _ (by omega)).trans u.tb), J.fl⟩
  have w2 : ub s2 144 = 2#64 := (wr_keep J o2 _ (by omega)).trans w1
  have R2 : RegsPreserved allClob s s2 := m1.all.trans r2 (fun _ h => h) (fun _ h => h)
  have O2 : MemEqOutside (RU T) s s2 := (mv_RU m1.mem).trans (wr_RU o2)
  unfold restC
  rcases res with ⟨p2, tw⟩ | ⟨p2, tw⟩
  swap
  · -- a twin
    rw [restUP, if_pos tw]
    obtain ⟨v, m, e⟩ := (mvStop hT F2 p2).2 (by rw [w2]; decide)
    obtain ⟨k0, hk0, q0⟩ := m.run
    refine Amt.go (k1 := k1 + k2 + k0) ((q1.trans q2).trans q0) (by omega) (by omega) (by omega) (Amt.pure ?_)
    exact ⟨(⟨m.pc, (m.env J E2).sp, m.all, mv_RU m.mem, e⟩ : FinU T U tl tr s2 v none).of R2 O2, by omega⟩
  rw [restUP_eq _ tw]
  obtain ⟨s3, m3, e3, w3⟩ := (mvClean hT F2 p2).2 w2
  obtain ⟨k3, hk3, q3⟩ := m3.run
  have E3 := m3.env J E2
  have L3 : LazyAt T s3 (.join β N tl tr) 1 0 (.join [] h.l h.r h.s h.q) := LazyAt.frameZ hT J.f le_rfl (fun j _ hj a ha => mv_keep m3.mem a (by
    have := Own.rangeZ hT hj ha; have := hT.F; have hM : MEMORY_BYTES = 2 ^ 24 := rfl; omega)) L2
  have R3 : RegsPreserved allClob s s3 := R2.trans m3.all (fun _ h => h) (fun _ h => h)
  have O3 : MemEqOutside (RU T) s s3 := O2.trans (mv_RU m3.mem)
  have key3 : ∀ x, (UB ≤ x ∧ x < UB + 144 ∨ 0x10000 ≤ x ∧ x < 0x110000 ∨ T.F ≤ x ∧ x < T.F + 112 ∨ T.F + 144 ≤ x ∧ x < 2 ^ 24) → gm s3 x = gm s x := fun x hx =>
    (mv_keep m3.mem _ (by omega)).trans ((wr_keep J o2 _ (by omega)).trans (mv_keep m1.mem _ (by omega)))
  have M3 : MarkZ s3 := mark_keep (fun x h1 h2 => (mv_keep m3.mem _ (by omega)).trans ((km x h1 h2).trans (mv_keep m1.mem _ (by omega)))) mz
  obtain ⟨-, half, -, -, -, l6, l7⟩ := L3
  rw [← H.ll, min_self] at l6
  rw [← H.lr, min_self] at l7
  have x1 : 206 * tot h.l ≤ Wk.wT 206 T tl 2 := (Nat.mul_le_mul_left _ t1).trans ((TopE.hard_le tl 2).trans (Nat.le_add_right _ _))
  have x2 : 206 * tot h.r ≤ Wk.wT 206 T tr 3 := (Nat.mul_le_mul_left _ t2).trans ((TopE.hard_le tr 3).trans (Nat.le_add_right _ _))
  have pre : PathInv (fun y : PSt × List Nat × PSt × List Nat => h.l.es <+: y.1.es ∧ h.r.es <+: y.2.2.1.es) (do
      let (l', _, ul) ← batchP c tl (k - 1) 0 h.l
      let (r', _, ur) ← batchP c tr (k - 1) 1 h.r
      pure (l', ul, r', ur)) := PathInv.bind (batch_pre c tl _ _ h.l) fun y hy => PathInv.bind (batch_pre c tr _ _ h.r) fun z hz => by
    obtain ⟨l', nl, ul⟩ := y
    obtain ⟨r', nr, ur⟩ := z
    exact ⟨hy, hz⟩
  have B := Top.Amt.inv (batch2 srAtU (batch_all srAtU (cL := 206) (by decide)) hT J.lim J.h4 J.f E3 ⟨l6, l7, H.el, H.er, pl, pr, wl, wr, M3⟩ x1 x2 e3 m3.pc) pre
  generalize hX : cW1 * (j + 1) = X
  refine Amt.go (k1 := k1 + k2 + k3) ((q1.trans q2).trans q3) (by omega) (by omega) (by omega) (Amt.bind B (by omega) ?_)
  rintro s4 ⟨l', ul, r', ur⟩ κ4 n4 hκ4 ⟨⟨w8, c1, c2⟩, pr1, pr2⟩
  dsimp only at w8 pr1 pr2 ⊢
  have r9 : s4.getReg .x9 = BitVec.ofNat 64 T.tb := w8.at1.2
  obtain ⟨n2a, n2b⟩ := EntT.node le_rfl w8.entL (AtE.root l' 2)
  obtain ⟨n3a, n3b⟩ := EntT.node (by decide) w8.entR (AtE.root r' 3)
  have b3 : T.bt 3 = β := by rw [← fb]; exact (hT.bt 2 nd2).2.1
  have rm2 := (hT.cap 2 nd2).2.2
  have rm3 := (hT.cap 3 nd3).2.2
  -- to `u2_root`
  have hM : MEMORY_BYTES = 2 ^ 24 := rfl
  have eo : BitVec.ofNat 64 T.tb + 24#64 = BitVec.ofNat 64 (T.tb + 24) := ad8 _ _
  obtain ⟨s5, q5, m5⟩ := goR srAtU s4 w8.pc (by rw [r9, eo]; exact ok (by omega) (by omega))
  rw [if_neg (by rw [r9, eo, flagM w8.env, J.fl]; decide)] at q5
  obtain ⟨s6, q6, p6, r6, m6⟩ := far_run 3 (by decide) s5 q5.pc
  have M6 : ∀ a, s6.getMem a = s4.getMem a := fun a => (m6 a).trans (m5 a)
  have g6 : RegsPreserved [.x5] s4 s6 := fun r hr => (r6 r).trans (q5.regs r hr)
  have E6 : Env T s6 := Env.out (rs := []) w8.env hT (fun q hq => g6 q (by revert q; decide)) (fun a _ => M6 a) (by simp) (by simp)
  have key6 : ∀ x, (UB ≤ x ∧ x < UB + 144 ∨ 0x10000 ≤ x ∧ x < 0x110000 ∨ T.F ≤ x ∧ x < T.F + 112 ∨ T.F + 144 ≤ x ∧ x < 2 ^ 24) → gm s6 x = gm s x := fun x hx =>
    (M6 _).trans ((wr_keep J w8.mem _ (by omega)).trans (key3 x hx))
  have half6 : gm s6 (Tab.sa 1 + 8) = BitVec.ofNat 64 h.s := ((M6 _).trans (keep_own hT w8.chg (j := 1) le_rfl (by omega) (by
    rintro (x | x)
    · have := x.geZ; omega
    · have := x.geZ; omega) (.inl ⟨by omega, by omega⟩))).trans half
  have l1 := pr1.length_le
  have l2 := pr2.length_le
  have T6 : TwoAt T β h.s l' r' ul ur s6 := {
    bt := ⟨fb, b3⟩
    half := half6
    st := by have := H.ll; have := H.lr; omega
    entL := EntsAt.same n2a fun _ _ _ _ => M6 _
    roomL := n2b
    entR := EntsAt.same n3a fun _ _ _ _ => M6 _
    roomR := n3b
    ulL := w8.ulL
    urL := w8.urL
    hdU := (M6 _).trans w8.hdU
    chU := chain_of (fun j _ => by rw [fldG, fldG]; exact congrArg (fun w : Word => w.toNat / 2 ^ 48 % 2 ^ 16) (M6 _)) w8.chU
    bkU := fun w hw => ⟨(M6 _).trans (w8.bkU w hw).1, chain_of (fun j _ => by rw [fldG, fldG]; exact congrArg (fun w : Word => w.toNat / 2 ^ 48 % 2 ^ 16) (M6 _)) (w8.bkU w hw).2⟩ }
  have old : ((pairsP β l' r' ul ur).filter fun p => !newI h.s p).length ≤ mH β h := old_le (chain_nodup w8.chU) (fun w hw => chain_nodup (by have := w8.bkU w (b3.symm ▸ hw); rw [b3] at this; exact this.2)) pr1 pr2 H.ll H.lr
  have ulC := w8.ulC
  have R6 : RegsPreserved allClob s s6 := (R3.trans w8.regs (fun _ h => h) (fun _ h => h)).trans g6 (fun _ h => h) (by decide)
  have O6 : MemEqOutside (RU T) s s6 := (O3.trans (wr_RU w8.mem)).trans fun a _ => M6 a
  have S := h2 s6 T U c β N k n j h.s tl tr l' r' ul ur p6 hT J.g.tu J.f J.g.up J.h4 J.g.F J.g.F2 J.g.tb J.g.hp J.ask E6 ⟨(g6 _ (by decide)).trans w8.at1.1, (g6 _ (by decide)).trans w8.at1.2⟩ T6
    (fixK J (fun x hx => key6 x (by omega)) u.fix) ((key6 _ (by omega)).trans u.n) ((key6 _ (by omega)).trans u.j) ((M6 _).trans ((wr_keep J w8.mem _ (by omega)).trans w3)) ((key6 _ (by omega)).trans u.tb) n1 n2 j2
  unfold u2C at S
  rw [hX] at S
  rw [mul_add] at c2
  refine Amt.go (Q := fun v y m' => FinU T U tl tr s v y ∧ n4 + m' + tot h.l + tot h.r ≤ tl.hardAt + tr.hardAt + n) (k1 := 4) (q5.run.trans q6) le_rfl le_rfl (by omega) (Amt.bind S (by omega) ?_)
  rintro s7 y κ7 n7 hκ7 ⟨r7, o7, sp7, m7, c7, res⟩
  have R7 := R6.trans r7 (c := allClob) (fun _ h => h) (fun _ h => h)
  have O7 := O6.trans (u2_RU J o7)
  have fin0 : s7.pc = ufP → Amt Sign.image s7 (pure none : OracleComp HashSpec (Option ((VT × VT) × BitVec 256))) (2 + 0) fun v y _ m' => FinU T U tl tr s v y ∧ n4 + (n7 + m') + tot h.l + tot h.r ≤ tl.hardAt + tr.hardAt + n := fun hp => by
    obtain ⟨v, q, F⟩ := failS (U := U) (tl := tl) (tr := tr) hp sp7
    exact Amt.steps (k1 := 2) q le_rfl le_rfl (Amt.pure ⟨F.of R7 O7, by omega⟩)
  rcases y with (_ | ⟨p, a⟩) | y
  · exact (fin0 res).mono (by omega) fun _ _ _ _ _ h => h
  · obtain ⟨p7, E7, hp, w7, -, tb7, -, i1, i2, ds, d1, -, d3⟩ := res
    have pm := pairs_mem (List.mem_filter.1 hp).1
    have P7 : PSrc T c tl tr (k - 1) l' r' p.1 p.2 s7 := by
      have P6 : PSrc T c tl tr (k - 1) l' r' p.1 p.2 s6 := ⟨fl, fr, w8.wl, w8.wr, w8.ulL _ pm.1, w8.urL _ pm.2, ent_keep hT fl le_rfl w8.wl w8.entL (S := fun _ => False) (fun a _ _ _ _ => M6 _) fun _ _ h => h,
        ent_keep hT fr (by decide) w8.wr w8.entR (S := fun _ => False) (fun a _ _ _ _ => M6 _) fun _ _ h => h⟩
      have key : ∀ x, 0x190000 ≤ x → x < srTabHi → gm s7 x = gm s6 x := fun x y1 y2 => by
        have hE : srTabHi = MS_TAB_END := rfl
        have hM : MEMORY_BYTES = 2 ^ 24 := rfl
        exact out_at o7 (by omega) (by simp only [u2R, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]; omega)
      refine ⟨fl, fr, P6.wl, P6.wr, P6.h1, P6.h2, EntT.same P6.el (fun j es a _ x hx z hz => ?_) le_rfl, EntT.same P6.er (fun j es a _ x hx z hz => ?_) (by decide)⟩
      · obtain ⟨j1, j2, -⟩ := AtE.nd' fl P6.wl a
        have := (EntT.node le_rfl P6.el a).2
        have := (hT.eb j ⟨j1, j2⟩).2
        exact key _ (by omega) (by omega)
      · obtain ⟨j1, j2, -⟩ := AtE.nd' fr P6.wr a
        have := (EntT.node (by decide) P6.er a).2
        have := (hT.eb j ⟨by omega, j2⟩).2
        exact key _ (by omega) (by omega)
    obtain ⟨v, n', k', z1, z2, z3, z4⟩ := pickU J p7 ⟨E7, tb7, J.fl⟩ w7 P7 i1 i2 d1 d3
    exact (Amt.steps (k1 := k') (K := 0) z3 z1 le_rfl (Amt.pure ⟨z4.of R7 O7, by omega⟩)).mono (by omega) fun _ _ _ _ _ h => h
  · exact (fin0 res).mono (by omega) fun _ _ _ _ _ h => h

/-! ### The first phase -/


end Alias29.Images.FieldTree.Sr.UO

