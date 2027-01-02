import Uniform2754ChainWarmProofTraceStreamSparse
namespace WarmCore.Intake.Light.Stream
open Token
set_option exponentiation.threshold 65536

def gone (n i g : Nat) : Bool :=
  if n=0 then g != 0 else decide (9<i ∨ (1<n ∧ 9<g))

def Blank (w : Occupancy) (i g : Nat) :=
  ∀ k g' c F G C, g ≤ g' → w k i g' c F G C = 0

theorem accZero (f : Nat → Nat) (n : Nat) (e : ∀ i, f i = 0) :
    accumulate f n = 0 := by
  induction n with
  | zero => rfl
  | succ n h => rw [accumulate, h, e]

theorem ageZero {w : Occupancy} {i g : Nat} (h : Blank w i g)
    (q a b R k t F G : Nat) : foldAge w q a b R k i (g+t) F G = 0 := by
  unfold foldAge
  apply accZero
  intro c
  apply accZero
  intro C
  rw [h k (g+t) c F G C (by omega), Nat.zero_mul]

theorem divzero (d : Nat) : (d-1)/d = 0 := by
  by_cases e : d=0
  · simp [e]
  exact Nat.div_eq_of_lt (by omega)

theorem dotZero {w : Occupancy} {i g : Nat} (h : Blank w i g)
    (q a b l F G : Nat) (A : Sheet) :
    dot l (entries (Flow.sample w q a b) l i g F G) A = 0 := by
  unfold dot
  apply accZero
  intro n
  apply accZero
  intro t
  suffices e : entries (Flow.sample w q a b) l i g F G n t = 0 by rw [e,Nat.zero_mul]
  unfold entries
  apply accZero
  intro H
  unfold feed
  split
  · rfl
  simp only [Flow.sample,Flow.aged,Flow.memo_eq,ageZero h,Bits.part,Nat.zero_shiftRight,
    Nat.zero_mod,Nat.zero_add,divzero,Nat.mul_zero]

theorem feeZero (l : Nat) (e : l<10) : Packet.fee l 0 = 0 := by
  have z : (List.range 10).all (fun x => Packet.fee x 0 == 0) = true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp z l (List.mem_range.mpr e))

theorem valueZero {w : Occupancy} {i g : Nat} (h : Blank w i g)
    (s : Setup) (n l F G : Nat) (e : l<10) : s.rank n w l i g F G = 0 := by
  simp only [Setup.rank,rows,Flow.price,Flow.memo_eq,dotZero h,feeZero l e]

theorem support (s : Setup) (n i g : Nat) (h : gone n i g = true) :
    Blank (s.state n) i g := by
  intro k g' c F G C hg
  cases n with
  | zero =>
    simp [gone] at h
    simp [Setup.state,root,Flow.start,show g'≠0 by omega]
  | succ n =>
    simp [gone] at h
    rw [Setup.state]
    unfold clip
    split
    · rfl
    rename_i hk
    have m : Blank (s.state n) g' c := by
      intro k' i' c' F' G' C' _
      cases n with
      | zero => omega
      | succ n =>
        rw [Setup.state]
        simp only [clip,if_pos (show 9 < k'+g' by omega)]
    unfold Flow.trim read
    rw [valueZero m _ _ _ _ _ (by omega)]
    simp [Bits.part]

#print axioms support

def atom (s : Setup) (n : Nat) (w : Occupancy) (l i g F G : Nat) :=
  let a := (Setup.age s.u n).1
  let b := (Setup.age s.u n).2
  decide (foldAge w s.q a b 1 l i g F G < large) &&
    (decide (9<l) || Flow.enough (Flow.sample w s.q a b)
      (bounds (s.stage n)) l i g F G)

def cell (s : Setup) (n : Nat) (w : Occupancy) (cached : Bank) (l i g F G : Nat) :=
  if gone n i g then decide (9<l) || (cached l i g F G == 0)
  else
  let a := (Setup.age s.u n).1
  let b := (Setup.age s.u n).2
  let V := entries (Sparse.sample w s.q a b) l i g F G
  decide (Sparse.fold w s.q a b 1 l i g F G < large) &&
    (decide (9<l) ||
      (decide (Sparse.dotProd l V (bounds (s.stage n) l)+2^500 ≤ large) &&
       (Packet.fee l (Sparse.dotProd l V (pairs (s.stage n) l)) == cached l i g F G)))

theorem verified {s : Setup} {n : Nat} {w : Occupancy} {cached : Bank} {l i g F G : Nat}
    (hw : w = s.state n) (h : cell s n w cached l i g F G = true) :
    atom s n w l i g F G = true ∧ (l < 10 → s.rank n w l i g F G = cached l i g F G) := by
  unfold cell at h
  split at h
  · rename_i hb
    have z : Blank w i g := by rw [hw];exact support s n i g hb
    constructor
    · have a := ageZero z s.q (Setup.age s.u n).1 (Setup.age s.u n).2 1 l 0 F G
      simp only [Nat.add_zero] at a
      simp only [atom,Flow.enough,a,dotZero z,Nat.zero_add,
        show decide (0<large) = true by decide +kernel,
        show decide (2^500 ≤ large) = true by decide +kernel,Bool.or_true,Bool.and_self]
    intro hl
    rw [valueZero z s n l F G hl]
    simp [show ¬9<l by omega] at h
    exact h.symm
  simp only [Sparse.fold_eq,Sparse.dot_eq,Sparse.sample_eq,Bool.and_eq_true,
    Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  constructor
  · simp only [atom,Flow.enough,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq]
    exact ⟨h.1,h.2.imp_right And.left⟩
  intro hl
  simp only [Setup.rank,rows,Flow.price,Flow.memo_eq]
  exact (h.2.resolve_left (by omega)).2

def slot (s : Setup) (n : Nat) (w : Occupancy) (cached : Bank) (l i : Nat) :=
  (List.range (s.q-l-i+1)).all fun g =>
    (List.range (min i 1+1)).all fun F =>
      (List.range (min g 1+1)).all fun G =>
        cell s n w cached l i g F G

def part (s : Setup) (n : Nat) (w : Occupancy) (cached : Bank) (l : Nat) :=
  (List.range (s.q-l+1)).all (slot s n w cached l)

theorem allChunk {p : Nat → Bool} {x y : List Nat}
    (a : x.all p = true) (b : y.all p = true) :
    (x ++ y).all p = true := by
  simp only [List.all_append, a, b, Bool.and_self]

theorem mapChunk {f : Nat → Nat} {x y z : List Nat}
    (a : x.map f = z.take x.length)
    (b : y.map f = z.drop x.length) :
    (x ++ y).map f = z := by
  rw [List.map_append, a, b, List.take_append_drop]

#print axioms allChunk
#print axioms mapChunk

theorem advance {s : Setup} {n : Nat} {w : Occupancy} {debt : Nat → Nat} {cached : Bank}
    (h : Saved s n w debt) (hq : 9 ≤ s.q)
    (ok : (List.range (s.q+1)).all (part s n w cached) = true) :
    let r := patch s.q (s.rank n w) cached
    Saved s (n+1) (clip s.late r) (nextLoss s n w r debt) := by
  simp only [part,slot,List.all_eq_true,List.mem_range] at ok
  apply extend h
  · simp only [limits,guards,List.all_eq_true,List.mem_range]
    intro l hl i hi g hg F hF G hG
    exact (verified h.seen (ok l hl i hi g hg F hF G hG)).1
  simp only [scan,List.all_eq_true,List.mem_range]
  intro l hl i hi g hg F hF G hG
  exact beq_iff_eq.mpr ((verified h.seen (ok l (by omega) i hi g hg F hF G hG)).2 hl)

#print axioms advance
