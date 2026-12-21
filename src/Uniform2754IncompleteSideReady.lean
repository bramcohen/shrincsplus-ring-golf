import Uniform2754IncompleteSideRowCover
namespace Uniform2754.SideEval.Wide.Lane
variable {p : Lane} {r : Nat} {s : Frame}

theorem initialReady (ok : p.Valid) : p.Ready p.last emptyFrame := by
  have empty : p.Active p.last [] := by
    constructor
    · simp [Ordered]
    · simp
    · simp
    intro b lo hi
    have := ok.stop
    omega
  refine ⟨empty,by simp [emptyFrame,Ordered],?_,?_⟩
  · intro a
    simpa [emptyFrame,tally] using ok.init
  intro hr a ha
  exact readCover ok empty.sorted (by simp) empty.limited empty.covers hr a ha

def tick (p : Lane) (r : Nat) (s : Frame) :=
  advance p.cost p.fits p.seed (p.t*p.w) p.gap r s

theorem nextReady (ok : p.Valid) (hr : r < p.last) (h : p.Ready (r+1) s)
    (pass : (p.tick r s).2.2 = true) : p.Ready r (p.tick r s) := by
  have live := nextActive ok hr h
  have len : (p.nextLive r s).length ≤ p.last := Nat.le_trans live.len (Nat.sub_le _ _)
  refine ⟨live,(collectOrdered _ _ _ _ _ live.sorted).1,?_,?_⟩
  · intro a
    have full : p.fits r (p.seed+tally 0 (p.items r (p.nextLive r s))) = true :=
      (Bool.and_eq_true _ _ |>.mp pass).2
    have lim : Limited p.w p.B (p.items r (p.nextLive r s)) :=
      collectedLimit _ _ _ _ _ _ _ ok.pos (fun e he _ => live.limited e he _)
    have slots : (p.items r (p.nextLive r s)).length ≤ p.last :=
      Nat.le_trans (collectedLength _ _ _ _ _) len
    have room := Nat.le_trans (Nat.mul_le_mul_right p.B (Nat.succ_le_succ slots)) ok.space
    have sub := passed a lim ok.base room (ok.bound r (Nat.le_of_lt hr) _ full)
    exact ok.narrow r (Nat.le_of_lt hr) _ _ (Nat.add_le_add_left (tallyMono _ _) _) sub full
  intro small a ha
  exact readCover ok live.sorted len live.limited live.covers small a ha

theorem rowReady (ok : p.Valid) (hr : r ≤ p.last) (pass : (p.row r).2.2 = true) :
    p.Ready r (p.row r) := by
  induction eq : p.last-r generalizing r with
  | zero =>
    have e : r = p.last := by omega
    subst r
    simpa [row,atRow,sweep] using initialReady ok
  | succ k ih =>
    have lo : r < p.last := by omega
    have e : p.row r = p.tick r (p.row (r+1)) := nextRow _ _ _ _ _ _ _ lo
    rw [e] at pass ⊢
    have prev : (p.row (r+1)).2.2 = true := (Bool.and_eq_true _ _ |>.mp pass).1
    exact nextReady ok lo (ih (r := r+1) lo prev (by omega)) pass

#print axioms rowReady
end Uniform2754.SideEval.Wide.Lane
