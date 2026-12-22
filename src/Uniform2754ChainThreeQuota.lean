import Uniform2754ChainThreeOuter
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant
variable {k : Fin 3} {n : ℕ} {j : Fin 44} {r : Ticket} {s : Fin 3}

def share (d m : ℕ) : ℚ := (min d m : ℕ) / (d:ℚ)

theorem shares {d : ℕ} (pos : 0 < d) (m : Fin n → ℕ)
    (h : d ≤ ∑ l, m l) : 1 ≤ ∑ l, share d (m l) := by
  have total : d ≤ ∑ l, min d (m l) := by
    by_cases big : ∃ l, d ≤ m l
    · obtain ⟨l,hl⟩ := big
      exact (min_eq_left hl).ge.trans
        (single_le_sum (f:=fun i => min d (m i)) (fun _ _ => Nat.zero_le _) (mem_univ l))
    push Not at big
    simpa only [min_eq_right (big _).le] using h
  unfold share
  rw [←sum_div,←Nat.cast_sum,le_div_iff₀ (by positivity : (0:ℚ) < d),one_mul]
  exact_mod_cast total

def demand (q z : ℕ) (j : Fin 44) (e : ℕ) :=
  if e=0 then 0 else Wave.longGoal q z (j.val+e+1) (8-e)

def outside (j : Fin 44) (e : ℕ) (g : Fin 3 ↪ Fin n) (k : Fin 3)
    (a : Bucket n) (r : Ticket) (l : Fin n) (i x : ℕ) :=
  l ∉ Set.range g ∧
  (Event.path k (a l)).site (j.val+1+remaining j) ≠
    (Event.path k r).site (j.val+1+remaining j) ∧
  Partial.markAt (Event.path k (a l)) (Event.path k r) (j.val+e) i x

def point (d e i x : ℕ) :=
  share d (Wave.amount 512 10 i x - 2^(9-(8-e)))

def witness (d : ℕ) (j : Fin 44) (e : ℕ) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (a : Bucket n) (r : Ticket) (l : Fin n) :=
  ∑ i ∈ range (8-e+1), ∑ x ∈ range (2^i/2+1),
    if outside j e g k a r l i x then point d e i x else 0

theorem pointNN (d e i x : ℕ) : 0 ≤ point d e i x := by
  unfold point share
  positivity

theorem witnessCover {g : Fin 3 ↪ Fin n} {a : Bucket n} {e : ℕ} {z : Tape k}
    (pin : pins j.val k a r (s,g)) (lo : 0 < e) (hi : e ≤ remaining j)
    (miss : ¬test j (s,g) a r z e) (d : ℕ) (l : Fin n) :
    share d (Wave.score (firstFrame k r (j.val+e)) (Event.tapes k a) (j.val+e+1) (8-e) l) ≤
      witness d j e g k a r l := by
  have nn (i x : ℕ) :
      0 ≤ if outside j e g k a r l i x then point d e i x else 0 := by
    split; exact pointNN ..; exact le_rfl
  rcases Nat.eq_zero_or_pos (Wave.score (firstFrame k r (j.val+e)) (Event.tapes k a)
    (j.val+e+1) (8-e) l) with zero|pos
  · rw [zero,show share d 0 = 0 by simp [share]]
    exact sum_nonneg fun i _ => sum_nonneg fun x _ => nn i x
  obtain ⟨i,lim,x,m,_,eq,hx⟩ := Wave.chosen pos
  have ok := fresh pin lo hi miss l pos
  have ex : (x.toNat:ℤ) = x := Int.toNat_of_nonneg m.1
  have bound : x.toNat < 2^i/2+1 := by
    have tmp : size i = ((2^i:ℕ):ℤ) := by simp [size]
    rw [tmp] at hx
    omega
  have mark : outside j e g k a r l i x.toNat := by
    unfold outside
    rw [ex]
    exact ⟨ok.1,ok.2,m⟩
  unfold witness
  refine le_trans ?_ (single_le_sum (fun t _ => sum_nonneg fun u _ => nn t u)
    (mem_range.mpr (Nat.lt_succ_of_le lim)))
  refine le_trans ?_ (single_le_sum (fun u _ => nn i u) (mem_range.mpr bound))
  rw [if_pos mark,eq,point,ex]

def charge (q z : ℕ) (j : Fin 44) (e : ℕ) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (a : Bucket n) (r : Ticket) : ℚ :=
  let d := demand q z j e
  if d=0 then 1 else ∑ l, witness d j e g k a r l

theorem chargeNN (q z : ℕ) (j : Fin 44) (e : ℕ) (g : Fin 3 ↪ Fin n)
    (k : Fin 3) (a : Bucket n) (r : Ticket) : 0 ≤ charge q z j e g k a r := by
  unfold charge
  dsimp only
  split
  · norm_num
  apply sum_nonneg
  intro l _
  refine sum_nonneg fun i _ => sum_nonneg fun x _ => ?_
  split; exact pointNN ..; exact le_rfl

theorem chargeCover (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (a : Bucket n) (y : Ticket)
    (pin : pins j.val k a r (s,g)) (e : ℕ)
    (ok : passesUntil (remaining j) (test j (s,g) a r (routed j s hj k r (a (g 2)) y)) e)
    {q z : ℕ} (hq : n ≤ q) (v : Wave.valid q z) :
    1 ≤ charge q z j e g k a r := by
  unfold charge
  dsimp only
  split
  · exact le_rfl
  next h =>
    have lo : 0 < e := Nat.pos_of_ne_zero (by intro he; simp [demand,he] at h)
    have area := missArea hj g a y pin e lo ok.1 (ok.2.1 lo) hq v (8-e)
    have eq : demand q z j e = Wave.longGoal q z (j.val+e+1) (8-e) :=
      if_neg lo.ne'
    dsimp only at area
    rw [←eq] at area
    exact (shares (Nat.pos_of_ne_zero h) _ area).trans
      (sum_le_sum fun l _ => witnessCover pin lo ok.1 (ok.2.1 lo) _ l)

theorem replaceTest (j : Fin 44) (s : Fin 3) (g : Fin 3 ↪ Fin n) (a : Bucket n)
    (x r : Ticket) (z : Tape k) :
    test j (s,g) (Function.update a (g 2) x) r z = test j (s,g) a r z := by
  funext e
  unfold test
  dsimp only
  congr 1
  apply congrArg Exists
  funext l
  by_cases hl : l ∈ Set.range g
  · simp [hl]
  rw [Function.update_of_ne (show l ≠ g 2 from fun h => hl ⟨2,h.symm⟩)]

def recover (j : Fin 44) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) (s : Fin 3)
    (a : Bucket n) (r : Ticket) (p : Tape k × Tape k) :=
  Function.update a (g 2)
    ((route (cut j s hj) k ((firstFrame k r j.val).turnBit true)).symm p).1

def terms (q z : ℕ) (j : Fin 44) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n) :
    Charges n k :=
  fun e s a r p =>
    let b := recover j hj g s a r p
    Masks.ind (pins j.val k b r (s,g)) * charge q z j e.val g k b r

/-- The original event is partitioned on the routed trajectory. Its extra
fee is one when no area is due, and a sum of single-label charges otherwise. -/
theorem quota (j : Fin 44) (hj : j.val ≤ 27) (g : Fin 3 ↪ Fin n)
    {q z : ℕ} (hq : n ≤ q) (v : Wave.valid q z) :
    occurrenceCost (shape j.val 3) k n ≤
      (n.descFactorial 3 : ℚ) * ∑ s, bill k (selected j g (terms q z j hj g) s) := by
  apply restart j hj g
  intro s a r x y e p ok
  dsimp only [terms,recover]
  rw [Equiv.symm_apply_apply]
  by_cases h : pins j.val k (Function.update a (g 2) x) r (s,g)
  · rw [Masks.ind,if_pos h,one_mul]
    refine chargeCover hj g _ y h e.val ?_ hq v
    rw [replaceTest,Function.update_self]
    exact ok
  simp [Masks.ind,h]

#print axioms witnessCover
#print axioms chargeCover
#print axioms quota

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
