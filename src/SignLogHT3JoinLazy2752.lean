import SignLogHT3JoinRange2752
import SignLogHT3WalkExhaust2752

/-!
The lazy completion of one join frame in mode one (docs/reduction/SignLogHT3WalkReturnPlan2752.md,
"Join phase design", pricing). The potential of join `f` is `recLeft (cap f) (c f) + joinCost`.
Each event costs at most the drop in that potential, and the drop is positive.

* `JAt.lazy` : from the seek at `f`, a fixed-hash segment reaches `loc 159` at `f`. Its HASH blocks
  number at most the records inserted at `f`, and its ordinary cycles plus the final potential are at
  most the first potential plus 25. Nothing changes away from `f`. At the end `f` is full, or it
  has no cursor and STEP has passed the children's total.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopSeek (loc Span Kept)

variable {im : Image} {b : Word} {r q s : MachineState} {M : Nat → Nat} {f : Nat}

def jPot (r : MachineState) (f : Nat) (c st : Nat → Nat) (cur : Nat → Word) : Nat :=
  recLeft (cap f) (c f) + joinCost r f (st f) (cur f)

def LazyOut (im : Image) (hash : Hash) (b : Word) (r : MachineState) (M : Nat → Nat) (f : Nat)
    (c st : Nat → Nat) (cur : Nat → Word) (q s : MachineState) : Prop :=
  ∃ t c' st' cur' B O, FixedSegment im hash (Eq t) s B O ∧ B + c f ≤ c' f ∧
    O + jPot r f c' st' cur' ≤ jPot r f c st cur + 25 ∧
    JAt b r M (loc b 159) f c' st' cur' q t ∧
    (∀ j, j ≠ f → c' j = c j ∧ st' j = st j ∧ cur' j = cur j) ∧
    (c' f = cap f ∨ (cur' f = 0 ∧ c (2*f) + c (2*f+1) ≤ st' f))

theorem LazyOut.cons {hash : Hash} {c st c₁ st₁ : Nat → Nat} {cur cur₁ : Nat → Word} {u : MachineState}
    {B₀ O₀ : Nat} (seg : FixedSegment im hash (Eq u) s B₀ O₀) (hb : B₀ + c f ≤ c₁ f)
    (ho : O₀ + jPot r f c₁ st₁ cur₁ ≤ jPot r f c st cur)
    (same : ∀ j, j ≠ f → c₁ j = c j ∧ st₁ j = st j ∧ cur₁ j = cur j)
    (tail : LazyOut im hash b r M f c₁ st₁ cur₁ q u) : LazyOut im hash b r M f c st cur q s := by
  obtain ⟨t, c', st', cur', B, O, seg2, hb2, ho2, ht, same2, fin⟩ := tail
  have := ht.lo
  have k1 := same (2*f) (by omega)
  have k2 := same (2*f+1) (by omega)
  refine ⟨t, c', st', cur', B₀ + B, O₀ + O, seg.bind (fun v e => e ▸ seg2), by omega, by omega, ht,
    fun j hj => ⟨(same2 j hj).1.trans (same j hj).1, (same2 j hj).2.1.trans (same j hj).2.1,
      (same2 j hj).2.2.trans (same j hj).2.2⟩, ?_⟩
  rcases fin with e | ⟨e1, e2⟩
  · exact .inl e
  · exact .inr ⟨e1, by rw [← k1.1, ← k2.1]; exact e2⟩

theorem LazyOut.stop {hash : Hash} {c st : Nat → Nat} {cur : Nat → Word} {t : MachineState} {n : Nat}
    (run : Steps im s n n t) (hn : n ≤ 25) (ht : JAt b r M (loc b 159) f c st cur q t)
    (fin : c f = cap f ∨ (cur f = 0 ∧ c (2*f) + c (2*f+1) ≤ st f)) :
    LazyOut im hash b r M f c st cur q s :=
  ⟨t, c, st, cur, 0, n, FixedSegment.steps run (.next rfl), by omega, by omega, ht,
    fun _ _ => ⟨rfl, rfl, rfl⟩, fin⟩

theorem recLeft_step {N c : Nat} (h : c < N) : recLeft N c = recLeft N (c+1) + recCost c := by
  unfold recLeft; rw [recSum_succ]; have := recSum_mono (Nat.succ_le_of_lt h)
  rw [recSum_succ] at this; omega

theorem owed_le (x : Nat) : owed x ≤ x / 2 + 1 := by unfold owed; omega

theorem JAt.lazy (code : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code) (hash : Hash) :
    ∀ n (c st : Nat → Nat) (cur : Nat → Word) (s : MachineState), jPot r f c st cur = n →
      JAt b r M b f c st cur q s → LazyOut im hash b r M f c st cur q s := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c st cur s hn h
  have lo := h.lo; have hf := h.hi
  have sc : stepCap f ≤ 2*7183+1 := by have := cap_small (2*f); unfold stepCap; omega
  have bnd := h.heap.bound f (by omega) le_rfl (by omega)
  have o3 : otherChild f (st f) < 824 := by unfold otherChild; omega
  have o2 : 1 ≤ otherChild f (st f) := by unfold otherChild; omega
  have sib := cap_sibling hf
  by_cases full : c f = cap f
  · obtain ⟨t, run, ht⟩ := h.full code full
    exact LazyOut.stop run (by omega) ht (.inl full)
  have room : c f < cap f := by omega
  have rl := recLeft_step room
  unfold recCost at rl
  have ow := owed_le (st f)
  have upd_same (c' : Nat → Nat) (st' : Nat → Nat) (cur' : Nat → Word) (v : Nat) (y : Word)
      (e1 : c' = Function.update c f v ∨ c' = c) (e2 : st' = Function.update st f (st f + 1) ∨ st' = st)
      (e3 : cur' = Function.update cur f y) :
      ∀ j, j ≠ f → c' j = c j ∧ st' j = st j ∧ cur' j = cur j := by
    intro j hj
    refine ⟨?_, ?_, ?_⟩
    · rcases e1 with e | e <;> rw [e]; rw [Function.update_of_ne hj]
    · rcases e2 with e | e <;> rw [e]; rw [Function.update_of_ne hj]
    · rw [e3, Function.update_of_ne hj]
  by_cases fresh : cur f = 0
  · rcases h.fresh code room fresh with ⟨dn, t, run, ht⟩ | ⟨nd, u, run, upc, keep, at24⟩
    · exact LazyOut.stop run (by omega) ht (.inr ⟨fresh, dn⟩)
    have lt : st f < stepCap f := by
      have := h.mem.bound (2*f) (by omega) (by omega)
      have := h.mem.bound (2*f+1) (by omega) (by omega)
      unfold stepCap; omega
    have jc : joinCost r f (st f) (cur f) = joinCost r f (st f) 0 := by rw [fresh]
    rcases h.range code tips twins keep upc at24 lt (Nat.zero_le _) (Nat.zero_le _) room hash with
      ⟨t, k, run2, hk, ht⟩ | ⟨v, i, kk, m, hi, hm, seg, hkk, y, yN, hv⟩
    · -- exhausted
      have adv := joinCost_advance (r := r) hf lt
      unfold stepCost at adv
      have mn := Nat.min_le_left (owed (st f)) (c (otherChild f (st f)))
      have pot : jPot r f c (Function.update st f (st f + 1)) (Function.update cur f 0) + 26 + k <
          jPot r f c st cur := by
        unfold jPot; rw [Function.update_self, Function.update_self, jc]; omega
      exact LazyOut.cons (FixedSegment.steps (run.trans run2) (.next rfl)) (by omega)
        (by omega) (upd_same _ _ _ 0 0 (.inr rfl) (.inl rfl) rfl)
        (ih _ (by omega) _ _ _ _ rfl ht)
    · -- a hit at partner i+1
      have yN' : y.toNat = listStart r (otherChild f (st f)) + 32 * (i + 1) := by
        rw [yN, h.start _ o2 o3]; ring
      have y0 : y ≠ 0 := by
        intro e; rw [e, show (0 : Word).toNat = 0 from rfl] at yN; have := h.above _ (by omega) o3; omega
      have sus := joinCost_suspend (r := r) lt y0 (pos_of yN')
      unfold stepCost at sus
      have pot : jPot r f (Function.update c f (c f + 1)) st (Function.update cur f y) +
          (26 + (m + (5 + (60 + kk)))) < jPot r f c st cur := by
        unfold jPot; rw [Function.update_self, Function.update_self, jc]
        have : owed (st f) - (i + 1) ≤ owed (st f) := Nat.sub_le _ _
        omega
      refine LazyOut.cons (FixedSegment.steps run seg) (by rw [Function.update_self]; omega)
        (by omega) (upd_same _ _ _ (c f + 1) y (.inl rfl) (.inr rfl) rfl)
        (ih _ (by omega) _ _ _ _ rfl hv)
  · obtain ⟨u, i, run, upc, keep, at24, i1, i2, i3, lt, hp⟩ := h.live code room fresh
    rcases h.range code tips twins keep upc at24 lt i2 i3 room hash with
      ⟨t, k, run2, hk, ht⟩ | ⟨v, i', kk, m, hi, hm, seg, hkk, y, yN, hv⟩
    · have lv := joinCost_live (r := r) lt fresh hp
      have mn := Nat.min_le_left (owed (st f)) (c (otherChild f (st f)))
      have pot : jPot r f c (Function.update st f (st f + 1)) (Function.update cur f 0) + 15 + k <
          jPot r f c st cur := by
        unfold jPot; rw [Function.update_self, Function.update_self]; omega
      exact LazyOut.cons (FixedSegment.steps (run.trans run2) (.next rfl)) (by omega)
        (by omega) (upd_same _ _ _ 0 0 (.inr rfl) (.inl rfl) rfl)
        (ih _ (by omega) _ _ _ _ rfl ht)
    · have yN' : y.toNat = listStart r (otherChild f (st f)) + 32 * (i + i' + 1) := by
        rw [yN, h.start _ o2 o3]
      have y0 : y ≠ 0 := by
        intro e; rw [e, show (0 : Word).toNat = 0 from rfl] at yN; have := h.above _ (by omega) o3; omega
      have mn := Nat.min_le_left (owed (st f)) (c (otherChild f (st f)))
      have mv := joinCost_move (r := r) (x := st f) fresh y0 hp (pos_of yN') (by omega) (by omega)
      have pot : jPot r f (Function.update c f (c f + 1)) st (Function.update cur f y) +
          (15 + (m + (5 + (60 + kk)))) < jPot r f c st cur := by
        unfold jPot; rw [Function.update_self, Function.update_self]; omega
      refine LazyOut.cons (FixedSegment.steps run seg) (by rw [Function.update_self]; omega)
        (by omega) (upd_same _ _ _ (c f + 1) y (.inl rfl) (.inr rfl) rfl)
        (ih _ (by omega) _ _ _ _ rfl hv)

#print axioms JAt.lazy

end Alias29.U2752.SignerLog.HT3Walk
