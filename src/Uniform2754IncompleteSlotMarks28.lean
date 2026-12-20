import Uniform2754IncompleteSlotMarks
import Uniform2754IncompleteSlotCert00
import Uniform2754IncompleteSlotCert01
import Uniform2754IncompleteSlotCert02
import Uniform2754IncompleteSlotCert03
import Uniform2754IncompleteSlotCert04
import Uniform2754IncompleteSlotCert05
import Uniform2754IncompleteSlotCert06
import Uniform2754IncompleteSlotCert07
import Uniform2754IncompleteSlotCert08
import Uniform2754IncompleteSlotCert09
import Uniform2754IncompleteSlotCert10
import Uniform2754IncompleteSlotCert11
import Uniform2754IncompleteSlotCert12
import Uniform2754IncompleteSlotCert13
import Uniform2754IncompleteSlotCert14
import Uniform2754IncompleteSlotCert15
import Uniform2754IncompleteSlotCert16
import Uniform2754IncompleteSlotCert17
import Uniform2754IncompleteSlotCert18
import Uniform2754IncompleteSlotCert19
import Uniform2754IncompleteSlotCert20
import Uniform2754IncompleteSlotCert21
import Uniform2754IncompleteSlotCert22
import Uniform2754IncompleteSlotCert23
import Uniform2754IncompleteSlotCert24
import Uniform2754IncompleteSlotCert25
import Uniform2754IncompleteSlotCert26
import Uniform2754IncompleteSlotCert27
import Uniform2754IncompleteSlotCert28
import Uniform2754IncompleteSlotCert29
import Uniform2754IncompleteSlotCert30
import Uniform2754IncompleteSlotCert31
import Uniform2754IncompleteSlotCert32
/-!
`marks` at every root of the slots of cuts 32 and 28 at load 28, from the 33 certificates
(judeallred-f1, CH40b).

`certs` lists the level-0 tree of each certificate with its classes and parameters, and
`certs_rep` collects what the certificate modules prove.  `marksData` reads `marks` from them, and
`marks_data` is the statement: for every capacity function that agrees with `capTab` where the
slots read it (`CapOk`), at every penalty `3, 8, 15`, cut `b ∈ {28, 32}`, slot `i ≤ 4` (the inner
quarter for `i < 4`) and `p ≤ 29` older names, `marks` is `marksData`.  The roots are checked in one
`decide +kernel` (`roots_ok`).
-/
namespace Uniform2754.IncompleteSlotMarks28

open IncompleteSlots IncompleteSolveEval IncompleteSolveCert IncompleteSlotMarks IncompleteSlotRoots

/-- The level-0 trees of the certificates, with classes and parameters. -/
noncomputable def certs : List (List Weight × Par × Tree) := [
  (IncompleteSlotCert00.cl, IncompleteSlotCert00.pp, IncompleteSlotCert00.C.getD 0 .leaf),
  (IncompleteSlotCert01.cl, IncompleteSlotCert01.pp, IncompleteSlotCert01.C.getD 0 .leaf),
  (IncompleteSlotCert02.cl, IncompleteSlotCert02.pp, IncompleteSlotCert02.C.getD 0 .leaf),
  (IncompleteSlotCert03.cl, IncompleteSlotCert03.pp, IncompleteSlotCert03.C.getD 0 .leaf),
  (IncompleteSlotCert04.cl, IncompleteSlotCert04.pp, IncompleteSlotCert04.C.getD 0 .leaf),
  (IncompleteSlotCert05.cl, IncompleteSlotCert05.pp, IncompleteSlotCert05.C.getD 0 .leaf),
  (IncompleteSlotCert06.cl, IncompleteSlotCert06.pp, IncompleteSlotCert06.C.getD 0 .leaf),
  (IncompleteSlotCert07.cl, IncompleteSlotCert07.pp, IncompleteSlotCert07.C.getD 0 .leaf),
  (IncompleteSlotCert08.cl, IncompleteSlotCert08.pp, IncompleteSlotCert08.C.getD 0 .leaf),
  (IncompleteSlotCert09.cl, IncompleteSlotCert09.pp, IncompleteSlotCert09.C.getD 0 .leaf),
  (IncompleteSlotCert10.cl, IncompleteSlotCert10.pp, IncompleteSlotCert10.C.getD 0 .leaf),
  (IncompleteSlotCert11.cl, IncompleteSlotCert11.pp, IncompleteSlotCert11.C.getD 0 .leaf),
  (IncompleteSlotCert12.cl, IncompleteSlotCert12.pp, IncompleteSlotCert12.C.getD 0 .leaf),
  (IncompleteSlotCert13.cl, IncompleteSlotCert13.pp, IncompleteSlotCert13.C.getD 0 .leaf),
  (IncompleteSlotCert14.cl, IncompleteSlotCert14.pp, IncompleteSlotCert14.C.getD 0 .leaf),
  (IncompleteSlotCert15.cl, IncompleteSlotCert15.pp, IncompleteSlotCert15.C.getD 0 .leaf),
  (IncompleteSlotCert16.cl, IncompleteSlotCert16.pp, IncompleteSlotCert16.C.getD 0 .leaf),
  (IncompleteSlotCert17.cl, IncompleteSlotCert17.pp, IncompleteSlotCert17.C.getD 0 .leaf),
  (IncompleteSlotCert18.cl, IncompleteSlotCert18.pp, IncompleteSlotCert18.C.getD 0 .leaf),
  (IncompleteSlotCert19.cl, IncompleteSlotCert19.pp, IncompleteSlotCert19.C.getD 0 .leaf),
  (IncompleteSlotCert20.cl, IncompleteSlotCert20.pp, IncompleteSlotCert20.C.getD 0 .leaf),
  (IncompleteSlotCert21.cl, IncompleteSlotCert21.pp, IncompleteSlotCert21.C.getD 0 .leaf),
  (IncompleteSlotCert22.cl, IncompleteSlotCert22.pp, IncompleteSlotCert22.C.getD 0 .leaf),
  (IncompleteSlotCert23.cl, IncompleteSlotCert23.pp, IncompleteSlotCert23.C.getD 0 .leaf),
  (IncompleteSlotCert24.cl, IncompleteSlotCert24.pp, IncompleteSlotCert24.C.getD 0 .leaf),
  (IncompleteSlotCert25.cl, IncompleteSlotCert25.pp, IncompleteSlotCert25.C.getD 0 .leaf),
  (IncompleteSlotCert26.cl, IncompleteSlotCert26.pp, IncompleteSlotCert26.C.getD 0 .leaf),
  (IncompleteSlotCert27.cl, IncompleteSlotCert27.pp, IncompleteSlotCert27.C.getD 0 .leaf),
  (IncompleteSlotCert28.cl, IncompleteSlotCert28.pp, IncompleteSlotCert28.C.getD 0 .leaf),
  (IncompleteSlotCert29.cl, IncompleteSlotCert29.pp, IncompleteSlotCert29.C.getD 0 .leaf),
  (IncompleteSlotCert30.cl, IncompleteSlotCert30.pp, IncompleteSlotCert30.C.getD 0 .leaf),
  (IncompleteSlotCert31.cl, IncompleteSlotCert31.pp, IncompleteSlotCert31.C.getD 0 .leaf),
  (IncompleteSlotCert32.cl, IncompleteSlotCert32.pp, IncompleteSlotCert32.C.getD 0 .leaf)]

theorem certs_rep : ∀ c ∈ certs, LevelRep c.2.1 c.1 c.2.2 ∧ 0 < c.2.1.Lv := by
  intro c hc
  simp only [certs, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by simpa using IncompleteSlotCert00.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert01.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert02.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert03.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert04.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert05.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert06.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert07.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert08.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert09.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert10.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert11.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert12.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert13.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert14.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert15.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert16.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert17.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert18.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert19.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert20.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert21.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert22.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert23.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert24.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert25.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert26.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert27.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert28.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert29.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert30.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert31.t_ok 0, by decide⟩
  · exact ⟨by simpa using IncompleteSlotCert32.t_ok 0, by decide⟩

/-- The certificate of a list of classes and a penalty. -/
noncomputable def findCert (cl : List Weight) (pen : ℕ) : Option (Par × Tree) :=
  (certs.find? fun c => c.1 == cl && c.2.1.pen == pen).map (·.2)

theorem findCert_rep (cl : List Weight) (pen : ℕ) (pp : Par) (T : Tree) (h : findCert cl pen = some (pp, T)) :
    LevelRep pp cl T ∧ 0 < pp.Lv ∧ pp.pen = pen := by
  unfold findCert at h
  cases hf : certs.find? (fun c => c.1 == cl && c.2.1.pen == pen) with
  | none => rw [hf] at h; cases h
  | some c =>
    rw [hf, Option.map_some, Option.some.injEq] at h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨h1, h2⟩ := certs_rep c hm
    obtain ⟨c1, c2, c3⟩ := c
    simp only [Prod.mk.injEq] at h h1 h2 hp
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨rfl, rfl⟩ := hp
    exact ⟨h1, h2, rfl⟩

/-- `marks` at load 28 read from the certificates. -/
noncomputable def marksData (pen : ℕ) (inner : Bool) (i t p : ℕ) : Option SPoly :=
  let sh := shape capTab inner i t 28 p
  if sh.2.1 ≤ 0 then none
  else match findCert (classes inner i sh.1 sh.2.2) pen with
    | none => none
    | some c => markVal c.1 28 ((lookup c.2 sh.2.1.toNat 28).getD dfl)

/-- The check of one root. -/
noncomputable def rootOk (pen : ℕ) (inner : Bool) (i t p : ℕ) : Bool :=
  let sh := shape capTab inner i t 28 p
  if sh.2.1 ≤ 0 then true
  else match findCert (classes inner i sh.1 sh.2.2) pen with
    | none => false
    | some c => match lookup c.2 sh.2.1.toNat 28 with
      | none => false
      | some x => markOk c.1 28 x

theorem marks_data_of (pen : ℕ) (inner : Bool) (i t p : ℕ) (h : rootOk pen inner i t p = true) :
    marks capTab pen inner i t 28 p = marksData pen inner i t p := by
  unfold rootOk at h
  unfold marksData
  generalize hsh : shape capTab inner i t 28 p = sh at h ⊢
  obtain ⟨J, need, tail⟩ := sh
  dsimp only at h ⊢
  by_cases hn : need ≤ 0
  · rw [if_pos hn]
    unfold marks
    rw [hsh]
    dsimp only
    rw [if_pos hn]
  · rw [if_neg hn] at h ⊢
    cases hc : findCert (classes inner i J tail) pen with
    | none => rw [hc] at h; cases h
    | some c =>
      rw [hc] at h
      dsimp only at h ⊢
      obtain ⟨pp, T⟩ := c
      obtain ⟨hT, hL, hpen⟩ := findCert_rep _ _ pp T hc
      cases hx : lookup T need.toNat 28 with
      | none => rw [hx] at h; cases h
      | some x =>
        rw [hx] at h
        rw [Option.getD_some, ← hpen]
        exact marks_eq capTab inner i t 28 p pp hL T J need.toNat tail
          (by rw [hsh, Int.toNat_of_nonneg (by omega)]) (by omega) hT x hx h

/-- All roots of cuts 28 and 32 check. -/
theorem roots_ok : ∀ pen ∈ [3, 8, 15], ∀ b ∈ [28, 32], ∀ i ∈ [1, 2, 3, 4], ∀ p < 30,
    rootOk pen false i (b + i) p = true ∧ (i < 4 → rootOk pen true i (b + i) p = true) := by
  decide +kernel

/-- `shape` reads the capacity function only where `CapOk` fixes it. -/
theorem shape_cap (capf : ℕ → ℕ → ℕ → ℕ) (hc : CapOk capf) (inner : Bool) (i t p : ℕ)
    (h1 : 29 ≤ t) (h2 : t ≤ 36) (hi : inner = true → t ≤ 35) :
    shape capf inner i t 28 p = shape capTab inner i t 28 p := by
  obtain ⟨ha, hb, hd⟩ := hc
  unfold shape
  cases inner
  · by_cases ht : t ≤ 34
    · simp only [Bool.false_eq_true, if_false, ht, if_true, hb (t + 11) (by omega) (by omega)]
    · simp only [Bool.false_eq_true, if_false, ht, hd]
  · simp only [if_true, ha (t + 10) (by omega) (by have := hi rfl; omega)]

theorem marks_cap (capf : ℕ → ℕ → ℕ → ℕ) (hc : CapOk capf) (pen : ℚ≥0) (inner : Bool) (i t p : ℕ)
    (h1 : 29 ≤ t) (h2 : t ≤ 36) (hi : inner = true → t ≤ 35) :
    marks capf pen inner i t 28 p = marks capTab pen inner i t 28 p := by
  unfold marks
  rw [shape_cap capf hc inner i t p h1 h2 hi]

/-- `marks` at every root of cuts 28 and 32 at load 28, for any capacity function that agrees with
`capTab` where the slots read it. -/
theorem marks_data (capf : ℕ → ℕ → ℕ → ℕ) (hc : CapOk capf) (pen : ℕ) (hp : pen ∈ [3, 8, 15])
    (b : ℕ) (hb : b ∈ [28, 32]) (i : ℕ) (hi : i ∈ [1, 2, 3, 4]) (p : ℕ) (hp30 : p < 30) :
    marks capf pen false i (b + i) 28 p = marksData pen false i (b + i) p
      ∧ (i < 4 → marks capf pen true i (b + i) 28 p = marksData pen true i (b + i) p) := by
  have hr := roots_ok pen hp b hb i hi p hp30
  have hb' : b = 28 ∨ b = 32 := by simpa using hb
  have hi' : 1 ≤ i ∧ i ≤ 4 := by simp at hi; omega
  refine ⟨?_, fun h4 => ?_⟩
  · rw [marks_cap capf hc _ false i (b + i) p (by omega) (by omega) (by simp)]
    exact marks_data_of pen false i (b + i) p hr.1
  · rw [marks_cap capf hc _ true i (b + i) p (by omega) (by omega) (fun _ => by omega)]
    exact marks_data_of pen true i (b + i) p (hr.2 h4)

#print axioms marks_data
#print axioms roots_ok

end Uniform2754.IncompleteSlotMarks28
