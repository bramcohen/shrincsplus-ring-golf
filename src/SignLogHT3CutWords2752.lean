import SignLogHT3JoinRun2752

/-!
What the frame-5 cut keeps from the walk entry `r`, in `TopBatch.read` form
(docs/reduction/SignLogHT3WalkReturnPlan2752.md, "Frame-5 handoff and the closing budget").

* `CutOff f j d` : the frame-word offsets the walk never changes, with USED and STOP for `j ≤ f`.
* `JAt.word` : at those offsets `read t = read r`.
* `JAt.count`, `JAt.stepRead`, `JAt.curRead`, `JAt.lowStep`, `JAt.curAddr` : the counts and the
  STEP/CUR words of the frames below the cut.
* `JAt.curForm` : a saved cursor below the cut is `START + 32 i` of the partner child.
* `JAt.completeRead` : the COMPLETE word of a finished frame.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {b pcv : Word} {r q t : MachineState} {M : Nat → Nat} {f : Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

def CutOff (f j d : Nat) : Prop :=
  d = 0 ∨ (d = 8 ∧ 2 ≤ j) ∨ (d = 12 ∧ j < 412) ∨ d = 16 ∨ (d = 20 ∧ 2 ≤ j) ∨
    (d = 48 ∧ 2 ≤ j) ∨ ((d = 52 ∨ d = 56) ∧ 2 ≤ j ∧ j ≤ f)

theorem lo_keep (h : JAt b r M pcv f c st cur q t) {j : Nat} (j1 : 1 ≤ j) (hj : j < 824) (d : Nat)
    (hd : d < 64) (h8 : d % 8 = 0) (h0 : d ≠ 0) (h24 : d ≠ 24) :
    lo32 t (HT3Walk.frame j + BitVec.ofNat 64 d) = lo32 q (HT3Walk.frame j + BitVec.ofNat 64 d) ∧
      hi32 t (HT3Walk.frame j + BitVec.ofNat 64 d) = hi32 q (HT3Walk.frame j + BitVec.ofNat 64 d) := by
  have m := h.heap.static h.shape j1 hj d hd h8 h0 h24
  unfold lo32 hi32; rw [m]; exact ⟨rfl, rfl⟩

theorem JAt.word (h : JAt b r M pcv f c st cur q t) (sr : Shape r M) (outs : Outs r) {j d : Nat}
    (j1 : 1 ≤ j) (hj : j < 824) (hd : CutOff f j d) :
    TopBatch.read t ((HT3Walk.frame j).toNat + d) = TopBatch.read r ((HT3Walk.frame j).toNat + d) := by
  have os : outStart q j = outStart r j := by
    unfold outStart; rw [h.start j j1 hj]
  rcases hd with rfl | ⟨rfl, j2⟩ | ⟨rfl, jt⟩ | rfl | ⟨rfl, j2⟩ | ⟨rfl, j2⟩ | ⟨e, j2, jf⟩
  · rw [Nat.add_zero, read_start t hj, read_start r hj, h.heap.start j j1 hj, h.start j j1 hj]
  · rw [read_frame t hj 8 (by decide), read_frame r hj 8 (by decide), word_lo t _ 8 rfl rfl,
      word_lo r _ 8 rfl rfl, (lo_keep h j1 hj 8 (by decide) rfl (by decide) (by decide)).1]
    have a : (lo32 q (HT3Walk.frame j + BitVec.ofNat 64 8)).toNat = listStart q j + 32 * cap j :=
      h.shape.limit j j2 hj
    have b' : (lo32 r (HT3Walk.frame j + BitVec.ofNat 64 8)).toNat = listStart r j + 32 * cap j :=
      sr.limit j j2 hj
    rw [a, b', h.start j j1 hj]
  · rw [read_frame t hj 12 (by decide), read_frame r hj 12 (by decide), word_hi t _ 12 8 rfl rfl,
      word_hi r _ 12 8 rfl rfl, (lo_keep h j1 hj 8 (by decide) rfl (by decide) (by decide)).2]
    have a : hi32 q (HT3Walk.frame j + BitVec.ofNat 64 8) = _ := (h.shape.modulus j j1 jt).2
    have b' : hi32 r (HT3Walk.frame j + BitVec.ofNat 64 8) = _ := (sr.modulus j j1 jt).2
    rw [a, b']
  · rw [read_frame t hj 16 (by decide), read_frame r hj 16 (by decide), word_lo t _ 16 rfl rfl,
      word_lo r _ 16 rfl rfl, (lo_keep h j1 hj 16 (by decide) rfl (by decide) (by decide)).1]
    have a : lo32 q (HT3Walk.frame j + BitVec.ofNat 64 16) = _ := h.shape.left j j1 hj
    have b' : lo32 r (HT3Walk.frame j + BitVec.ofNat 64 16) = _ := sr.left j j1 hj
    rw [a, b']
  · rw [read_frame t hj 20 (by decide), read_frame r hj 20 (by decide), word_hi t _ 20 16 rfl rfl,
      word_hi r _ 20 16 rfl rfl, (lo_keep h j1 hj 16 (by decide) rfl (by decide) (by decide)).2]
    have a : hi32 q (HT3Walk.frame j + BitVec.ofNat 64 16) = _ := h.shape.parent j j2 hj
    have b' : hi32 r (HT3Walk.frame j + BitVec.ofNat 64 16) = _ := sr.parent j j2 hj
    rw [a, b']
  · rw [h.mem.outW j j2 hj, outs.out j j2 hj, os]
  · rcases e with rfl | rfl
    · rw [(h.mem.fresh j j2 jf).1, outs.used j j2 hj, os]
    · rw [(h.mem.fresh j j2 jf).2, outs.stop j j2 hj, os]

theorem JAt.count (h : JAt b r M pcv f c st cur q t) {j : Nat} (j2 : 2 ≤ j) (jf : j ≤ f)
    (hj : j < 824) :
    TopBatch.read t ((HT3Walk.frame j).toNat + 4) = listStart r j + 32 * c j ∧ c j ≤ cap j := by
  rw [read_end t hj, h.heap.finish j j2 jf hj, h.start j (by omega) hj]
  exact ⟨rfl, h.heap.bound j j2 jf hj⟩

theorem JAt.stepRead (h : JAt b r M pcv f c st cur q t) {j : Nat} (j1 : 1 ≤ j) (jf : j ≤ f)
    (hj : j < 412) : TopBatch.read t ((HT3Walk.frame j).toNat + 24) = st j % 2^64 := by
  rw [read_frame t (by omega) 24 (by decide), h.heap.step j j1 jf hj, BitVec.toNat_ofNat]

theorem JAt.curRead (h : JAt b r M pcv f c st cur q t) {j : Nat} (j1 : 1 ≤ j) (jf : j ≤ f)
    (hj : j < 412) : TopBatch.read t ((HT3Walk.frame j).toNat + 28) = (cur j).toNat := by
  rw [read_frame t (by omega) 28 (by decide), h.heap.cursor j j1 jf hj]

theorem JAt.lowStep (h : JAt b r M pcv f c st cur q t) {j : Nat} (j2 : 2 ≤ j) (jf : j < f) :
    st j + (if cur j = 0 then 0 else 1) ≤ 2 * cap (2 * j) := h.low j j2 jf

/-- A saved cursor below the cut is an aligned record address. -/
theorem JAt.curAddr (h : JAt b r M pcv f c st cur q t) {j : Nat} (j2 : 2 ≤ j) (jf : j < f)
    (hy : cur j ≠ 0) :
    0x2060 ≤ (cur j).toNat ∧ (cur j).toNat % 8 = 0 ∧ (cur j).toNat ≤ 2^24 := by
  have hf := h.hi
  obtain ⟨_, i, _, _, i3, e⟩ := h.curOk j j2 (by omega) hy
  have o2 : 2 ≤ otherChild j (st j) := by unfold otherChild; omega
  have o3 : otherChild j (st j) < 824 := by unfold otherChild; omega
  have lo := h.shape.listLo _ o2 o3
  have al := h.shape.listAlign _ o2 o3
  have tp := h.top _ o2 o3
  have bd : c (otherChild j (st j)) ≤ cap (otherChild j (st j)) := by
    by_cases ob : otherChild j (st j) ≤ f
    · exact h.heap.bound _ o2 ob o3
    · exact h.mem.bound _ (by omega) o3
  rw [← h.start _ (by omega) o3] at e
  omega

/-- A saved cursor below the cut points at a record of the partner child. -/
theorem JAt.curForm (h : JAt b r M pcv f c st cur q t) {j : Nat} (j2 : 2 ≤ j) (jf : j < f)
    (hy : cur j ≠ 0) :
    ∃ i, i ≤ c (otherChild j (st j)) ∧
      (cur j).toNat = listStart r (otherChild j (st j)) + 32 * i := by
  have hf := h.hi
  obtain ⟨_, i, _, _, i3, e⟩ := h.curOk j j2 (by omega) hy
  exact ⟨i, i3, e⟩

theorem JAt.completeRead (h : JAt b r M pcv f c st cur q t) {j : Nat} (fj : f < j) (hj : j < 824) :
    TopBatch.read t ((HT3Walk.frame j).toNat + 44) = listStart r j + 32 * c j ∧ c j ≤ cap j := by
  rw [(h.mem.done j fj hj).complete, h.start j (by omega) hj]
  exact ⟨rfl, h.mem.bound j fj hj⟩

#print axioms JAt.word
#print axioms JAt.curAddr


/-- `q` is a frame word, frames 1–823, at an offset the walk keeps up to the frame-5 cut. -/
def CutAddr (q : Nat) : Prop :=
  0x92040 ≤ q ∧ q < 0x92000 + 64 * 824 ∧ CutOff 5 ((q - 0x92000) / 64) ((q - 0x92000) % 64)

instance (q : Nat) : Decidable (CutAddr q) := by unfold CutAddr CutOff; infer_instance

/-- At the frame-5 cut every `CutAddr` word reads as at the walk entry. -/
theorem cut_read (ht : JAt b r M pcv 5 c st cur q t) (sr : Shape r M) (outs : Outs r) {a : Nat}
    (ha : CutAddr a) : TopBatch.read t a = TopBatch.read r a := by
  obtain ⟨lo, hi, off⟩ := ha
  have e : a = (HT3Walk.frame ((a - 0x92000) / 64)).toNat + (a - 0x92000) % 64 := by
    rw [frame_nat (by omega)]; omega
  rw [e]
  exact ht.word sr outs (by omega) (by omega) off

/-- The frame words the launch's address lists name are all `CutAddr`. -/
theorem cut_lists : ∀ a ∈ [0x9204c, 0x92050, 0x92080, 0x92088, 0x92090, 0x92094, 0x920b0,
    0x920b4, 0x920b8, 0x920c0, 0x920d0, 0x920d4, 0x920f0, 0x920f8, 0x92130, 0x92170, 0x921b0,
    0x921f0, 0x920f4, 0x9208c, 0x920c8, 0x92100, 0x92110, 0x92114, 0x92134, 0x92138, 0x92140,
    0x92230, 0x92270, 0x92108, 0x92150, 0x92154, 0x92174, 0x92178, 0x922b0, 0x922f0, 0x92180,
    0x921c0, 0x92200, 0x92240], CutAddr a := by decide

#print axioms cut_read
#print axioms cut_lists


/-! Frame facts at a cut in plain addresses, as the launch's layouts read them. -/

theorem JAt.startAt (h : JAt b r M pcv f c st cur q t) {j : Nat} (j1 : 1 ≤ j) (hj : j < 824) :
    TopBatch.read t (0x92000 + 64 * j) = listStart r j := by
  rw [← frame_nat (j := j) (by omega), read_start t hj, h.heap.start j j1 hj, h.start j j1 hj]

theorem JAt.countAt (h : JAt b r M pcv f c st cur q t) {j : Nat} (j2 : 2 ≤ j) (jf : j ≤ f)
    (hj : j < 824) :
    TopBatch.read t (0x92000 + 64 * j + 4) = listStart r j + 32 * c j ∧ c j ≤ cap j := by
  rw [← frame_nat (j := j) (by omega)]; exact h.count j2 jf hj

/-- A completed child's list, as the resume levels read it. -/
theorem JAt.kidList (h : JAt b r M pcv f c st cur q t) {j : Nat} (fj : f < j) (hj : j < 824) :
    ∃ i ≤ cap j, TopBatch.read t (0x92000 + 64 * j + 44) =
      TopBatch.read t (0x92000 + 64 * j) + 32 * i := by
  have e := h.completeRead fj hj
  rw [frame_nat (by omega)] at e
  refine ⟨c j, e.2, ?_⟩
  rw [e.1, h.startAt (by omega) hj]

/-- A completed child's outputs: the USED word and the rows. -/
theorem JAt.childOut (h : JAt b r M pcv f c st cur q t) (outs : Outs r) {k : Nat} (fk : f < k)
    (hk : k < 824) :
    ∃ n ≤ cap k, TopBatch.read t (0x92000 + 64 * k + 52) =
        TopBatch.read r (0x92000 + 64 * k + 48) + 4 * n ∧
      ∀ i < n, TopHash.Span (TopBatch.w (TopBatch.read t
        (TopBatch.read r (0x92000 + 64 * k + 48) + 4 * i))) 32 := by
  have lo := h.lo
  obtain ⟨ys, len, _, used, rows⟩ := child_facts h fk hk
  have os : outStart q k = TopBatch.read r (0x92000 + 64 * k + 48) := by
    rw [← frame_nat (j := k) (by omega), outs.out k (by omega) hk]
    unfold outStart; rw [h.start k (by omega) hk]
  rw [os, frame_nat (by omega)] at used
  rw [os] at rows
  exact ⟨ys.length, len, used, rows⟩

/-- A saved join below the cut: its step and cursor words. -/
theorem JAt.savedJoin (h : JAt b r M pcv f c st cur q t) {j : Nat} (j2 : 2 ≤ j) (jf : j < f) :
    TopBatch.read t (0x92000 + 64 * j + 24) ≤ 2 * cap (2 * j) ∧
      (TopBatch.read t (0x92000 + 64 * j + 28) = 0 ∨
        (TopBatch.read t (0x92000 + 64 * j + 24) < 2 * cap (2 * j) ∧
          0x2060 ≤ TopBatch.read t (0x92000 + 64 * j + 28) ∧
          TopBatch.read t (0x92000 + 64 * j + 28) % 8 = 0 ∧
          TopBatch.read t (0x92000 + 64 * j + 28) ≤ 2^24 ∧
          ∃ i, TopBatch.read t (0x92000 + 64 * j + 28) =
            listStart r (otherChild j (st j)) + 32 * i)) := by
  have hf := h.hi
  have sr := h.stepRead (j := j) (by omega) (by omega) (by omega)
  have cr := h.curRead (j := j) (by omega) (by omega) (by omega)
  rw [frame_nat (by omega)] at sr cr
  rw [sr, cr]
  have low := h.lowStep j2 jf
  have m : st j % 2^64 ≤ st j := Nat.mod_le _ _
  by_cases hy : cur j = 0
  · rw [if_pos hy] at low
    exact ⟨by omega, .inl (by rw [hy]; rfl)⟩
  · rw [if_neg hy] at low
    obtain ⟨a1, a2, a3⟩ := h.curAddr j2 jf hy
    obtain ⟨i, _, e⟩ := h.curForm j2 jf hy
    exact ⟨by omega, .inr ⟨by omega, a1, a2, a3, i, e⟩⟩

theorem otherChild_cases (j x : Nat) : otherChild j x = 2 * j ∨ otherChild j x = 2 * j + 1 := by
  unfold otherChild; omega

#print axioms JAt.kidList
#print axioms JAt.childOut
#print axioms JAt.savedJoin

end Alias29.U2752.SignerLog.HT3Walk
