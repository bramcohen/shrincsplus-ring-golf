import SignLogRingReadParams2752

/-! See docs/reduction/SignLogRingRead2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Verifier
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

namespace RowRead
open Alias29.U2752.Signer.Scan
open Uniform2752.Digest (Accepted)
open Verifier.Unary (Node)
open Verifier.Descriptors (profileIndex)
variable {A : Accepted} {h : Hash} {sig : Wire.Sig2752 (profileIndex A)}

open RingRows (Frame Safe addr degree width w)
open RingRows.LogCharge (siblingTag guardTag Tags)
open RingRows.Twin (initial atWord cell labelAt closeAt closePlain Computed
  target capRad RowWay PrefixCells RowInput DescentLog parentAt labelPair)
variable {s t u v : MachineState} {d j k : ℕ}

structure LayerAt (h : Hash) (A : Accepted) (j : ℕ) (s t : MachineState) : Prop where
  pair : j < 45 → parentAt h (Unpack.tag A) j (active A j) (Forward.rowCap j)
    (labelPair s j (active A j)) = labelAt t j (active A j)
  sibling : Unary.ordinary h (Unpack.tag A) (w (initial (other A j) j)) (Forward.value A j)
    (atWord t (cell (j+1))) = labelAt t j (other A j)
  guard : j = 45 →
    closeAt h (Unpack.tag A) (w (initial (active A j) j))
      (if Forward.value A 46 = 22 then 135 else 131) (Forward.value A 46+13)
      (atWord t (cell 0)) = labelAt t j (active A j)
  upper : ∀ m, j < m → m ≤ 45 → atWord t (cell (m+1)) = atWord s (cell (m+1))
  first : j < 45 → atWord t (cell 0) = atWord s (cell 0)

theorem atWord_move (same : t.mem = s.mem) (q : BitVec 64) : atWord t q = atWord s q := by
  unfold atWord MachineState.getMem
  rw [same]

theorem label_move (same : t.mem = s.mem) (j : ℕ) : labelAt t j = labelAt s j := by
  funext i
  exact atWord_move same _

theorem endLayer (p : Params A s) (hj : j ≤ 45) (before : u.mem = s.mem)
    (tags : Tags j s u) (after : t.mem = v.mem)
    (line : PrefixCells h (Forward.depth A) j (degree s j)
      (width (Forward.depth A) j) u v) : LayerAt h A j s t := by
  have head : u.getMem 4096 = Unpack.tag A := (congrFun before 4096).trans p.head
  obtain ⟨l,r⟩ := Forward.in_row (Forward.seed_lt A) (Forward.route A) j
  have own := line.data (active A j) l
  have alt := line.data (other A j) r
  have z (lt : j < 45) : u.getReg .x31 = 0 := tags.guard.trans (if_neg lt.ne)
  constructor
  · intro lt
    have eq := own.parent (z lt)
    rw [head,p.count lt,labelPair,label_move before] at eq
    rw [labelPair,label_move after]
    exact eq
  · have lim : Forward.value A j ≤ degree s j := by
      have small : Forward.value A j ≤ Forward.rowCap j :=
        Forward.digit_le (Alphabet.decode (Verifier.RingDigits.rankOf A)) j (by omega)
      rcases eq_or_lt_of_le hj with e|lt
      · subst j
        exact small.trans (by decide : 13 ≤ 35)
      · rw [p.count lt]
        exact small
    have rad : capRad u (degree s j) (Forward.value A j) = 131 := by
      rcases eq_or_lt_of_le hj with e|lt
      · subst j
        have small : Forward.value A 45 ≤ 13 := Forward.digit_le (Alphabet.decode (Verifier.RingDigits.rankOf A)) 45 (by decide)
        exact if_neg (fun bad => absurd (show Forward.value A 45 = 35 from bad.1) (by omega))
      · exact if_neg (fun bad => bad.2 (z lt))
    have eq := alt.read (j+1) (by omega) _ lim
      (.inl ⟨rfl,(tags.want.trans (p.mate hj)).symm⟩)
    rw [head,rad,closePlain] at eq
    rw [atWord_move after,label_move after]
    exact eq
  · intro e
    subst j
    have lim : Forward.value A 46 ≤ 22 :=
      (Forward.guard_digits (Alphabet.decode (Verifier.RingDigits.rankOf A))).2.2.1
    have rad : capRad u (degree s 45) (Forward.value A 46+13) =
        if Forward.value A 46 = 22 then 135 else 131 := by
      have nz := tags.seed rfl
      change (if Forward.value A 46+13 = 35 ∧ u.getReg .x31 ≠ 0 then _ else _) = _
      split_ifs <;> first | rfl | omega | contradiction
    have tag := (tags.guard.trans (if_pos rfl)).trans p.guard
    have eq := own.read 0 (by decide) (Forward.value A 46+13)
      (show Forward.value A 46+13 ≤ 35 by omega) (.inr ⟨rfl,tag.symm⟩)
    rw [head,rad] at eq
    rw [atWord_move after,label_move after]
    exact eq
  · intro m lo hi
    rw [atWord_move after,← atWord_move before]
    apply line.keep _ (by omega)
    intro c hc k hk pick
    rcases pick with ⟨e,_⟩|⟨e,_⟩ <;> omega
  · intro lt
    rw [atWord_move after,← atWord_move before]
    apply line.keep _ (by decide)
    intro c hc k hk pick
    rcases pick with ⟨e,_⟩|⟨_,e⟩
    · omega
    rw [z lt] at e
    have := RingRows.width_max (Forward.depth A) j
    have := p.small hj
    have nat := congrArg BitVec.toNat e
    simp only [w,initial,BitVec.toNat_ofNat,BitVec.toNat_zero] at nat
    omega

#print axioms atWord_move
#print axioms label_move
#print axioms endLayer
end RowRead
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
