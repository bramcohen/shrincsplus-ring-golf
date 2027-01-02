import Uniform2754OrdinaryHistoryArrivalCut
import Alias29ContactsPairSweep
import Alias29ContactsDrawAll
import Uniform2754OrdinaryHistoryPrefix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 2400000
set_option maxRecDepth 13000
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {u b k : ℕ} {key : X → Fin u}
    {w : Path} {Z : H → Finset X} {M : H → ℚ} {g : H → Status} {z B : ℚ}

theorem needSize : ∀ i,∀ d : Mask,
    (needMask i d).card = i.toNat + (d.filter (fun j => j ≠ 3)).card := by decide +kernel

theorem needPower (i : Bool) (r : ℚ) :
    ∑ d : Mask, r^(needMask i d).card = r^i.toNat * ((1+r)^3*2) := by
  let f := fun j : Fin 4 => if j ≠ 3 then r else 1
  have s (d : Mask) : r^(needMask i d).card = r^i.toNat * ∏ j ∈ d, f j := by
    rw [needSize,pow_add,←prod_const,prod_filter]
  simp_rw [s]
  rw [←mul_sum,←powerset_univ,←prod_one_add,Fin.prod_univ_four]
  simp only [f,if_pos (show (0 : Fin 4) ≠ 3 by decide),
    if_pos (show (1 : Fin 4) ≠ 3 by decide),if_pos (show (2 : Fin 4) ≠ 3 by decide),
    if_neg (by simp : ¬(3 : Fin 4) ≠ 3)]
  ring

omit [DecidableEq H] [Fintype H] in
theorem quoteBound (hB : 0 ≤ B) (d : Mask) (mark : Marks H)
    {F : (H → Status) → ℚ} (cap : ∀ x,F x ≤ B)
    (r : H → Choice) (t : H → Fin (radix b)) :
    quoteWord b d F g mark r t ≤ B := by
  have : Nonempty (Fin (radix b)) := ⟨⟨0,(Paths.limits b).1⟩⟩
  have one (P : Fin (radix b) → Prop) : avg (fun i => Masks.ind (P i)) ≤ 1 := by
    rw [← avgConst (A:=Fin (radix b)) 1]
    apply avgMono
    intro i
    unfold Masks.ind
    split <;> norm_num
  unfold quoteWord
  apply le_trans (mul_le_mul_of_nonneg_left (cap _) (nonnegAvg _))
  exact (mul_le_mul_of_nonneg_right (one _) hB).trans (by rw [one_mul])

def keepFee (u b k : ℕ) (f : Fin 4 → Bool) (mark : Marks H) (Q : Quotes H)
    (i s : Bool) (g : H → Status) :=
  ∑ d : Mask,jointSum g u b f (needMask i d) mark
    (kept (b:=b) k (needMask i d) g
      (quoteWord b d (Q (b+1) (pending d) (paid s d)) g mark)) / (radix b:ℚ)^Fintype.card H

theorem advance16 (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hq : Fintype.card H ≤ 28) (hB : 0 ≤ B) (f : Fin 4 → Bool) (mark : Marks H)
    (Q : Quotes H) (i s : Bool) (cap : ∀ l h v,Q (b+1) l h v ≤ B) :
    advanceFee u b f mark Q i s g ≤ keepFee u b 16 f mark Q i s g + B*(7/(10:ℚ)^16) := by
  unfold advanceFee keepFee
  have h (d : Mask) := cut16 (m:=needMask i d) hu old hq hB f mark
    (quoteBound (g:=g) (b:=b) hB d mark (cap (pending d) (paid s d)))
  apply le_trans (sum_le_sum (s:=univ) (fun d _ => h d))
  rw [sum_add_distrib,←mul_sum,needPower,mul_assoc]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hB
  cases i <;> norm_num

theorem advanceCut (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hq : Fintype.card H ≤ 28) (hB : 0 ≤ B) (f : Fin 4 → Bool) (mark : Marks H)
    (Q : Quotes H) (i s : Bool) (cap : ∀ l h v,Q (b+1) l h v ≤ B) (hz : 1 ≤ z) :
    advanceFee u b f mark Q i s g ≤ keepFee u b k f mark Q i s g +
      B*((1+z/32)^28/z^k)*((49/256:ℚ)^i.toNat*((1+49/256:ℚ)^3*2)) := by
  unfold advanceFee keepFee
  have h (d : Mask) := (truncation (k:=k) (m:=needMask i d) hu old hz hB f mark
    (quoteBound (g:=g) (b:=b) hB d mark (cap (pending d) (paid s d)))).trans
      (add_le_add le_rfl (bound28 hq hz hB))
  apply le_trans (sum_le_sum (s:=univ) (fun d _ => h d))
  rw [sum_add_distrib,←mul_sum,needPower]

#print axioms advanceCut
#print axioms needPower
#print axioms advance16
end

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ} {g : H → Status}
    {f : Fin 4 → Bool} {l : H → Role}

def regular (b : ℕ) : Status → Prop
  | .pending | .centered => True
  | .released a i r m => a < b ∧ i < 4 ∧ Available r i m

def domain (b : ℕ) (g : H → Status) := ∀ j,regular b (g j)

theorem empty (u b : ℕ) {v : Status} (h : regular b v) :
    History (X:=Empty) Empty.elim (u:=u) Empty.elim (signPath false) ∅ b 0 v := by
  have nil {K : Type} (key : Empty → K) (n : ℕ) :
      Sparse Empty.elim key ∅ n 0 := by
    intro T sub _
    simp [show T=∅ from subset_empty.mp sub]
  refine ⟨by simp,?_⟩
  cases v with
  | centered => exact nil _ _
  | pending => simp only [zero_div]; exact ⟨nil _ _,by simp⟩
  | released a i r m =>
    refine ⟨?_,h.1,h.2.1,h.2.2,by simp,by simp⟩
    rw [zero_div]
    exact nil _ _

theorem activeValid : ∀ s : Fin 5,∀ r ∈ Run.dark :: active s.val,r.finalBit ≤ 4 := by
  decide +kernel
theorem centerValid : ∀ r ∈ rootRuns,r.finalBit ≤ 4 := by decide +kernel
theorem reservedValid : ∀ i : Fin 4,∀ o d : Bool,
    ∀ r ∈ Choice.reserved i.val o d,r.shape.finalBit ≤ 4 := by decide +kernel

theorem edge {v : Status} {s : Role} {r : Choice} (h : r ∈ offers v u b f s) :
    r.shape.finalBit ≤ 4 := by
  cases s with
  | none =>
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    rw [menu] at hr
    split at hr
    · exact centerValid _ hr
    exact activeValid ⟨starts u b,by unfold starts;split_ifs <;> omega⟩ r hr
  | some p =>
    obtain ⟨i,o⟩ := p
    rw [offers] at h
    split at h
    · contradiction
    exact reservedValid i o (f i) r h

omit [Fintype H] [DecidableEq H] in
theorem next (h : domain b g) (i : Choices g u b f l) :
    domain (b+1) (afterwards b g defer (picked i)) := by
  intro j
  have old := h j
  have z := edge ((offers (g j) u b f (l j)).get_mem (i j))
  have e : (picked i j).shape.finalBit ≤ 4 := z
  unfold afterwards Status.after
  split
  · cases he : g j <;> simp [regular,he] at old ⊢
    exact ⟨by omega,old.2⟩
  split
  · trivial
  exact ⟨by omega,by omega,safeDefer _ _⟩

omit [DecidableEq H] in
theorem obligated {m : Mask} {a : Labeling m H} (i : Choices g u b f (role a)) :
    m.card*2 ≤ count g (picked i) := by
  rw [←roleNumber a]
  apply card_le_card
  intro j hj
  have nr := (mem_filter.mp hj).2
  have e : picked i j ∈ offers (g j) u b f (role a j) := List.get_mem ..
  cases he : role a j with
  | none => contradiction
  | some p =>
    obtain ⟨t,o⟩ := p
    rw [he,offers] at e
    split at e
    · contradiction
    rename_i h
    exact mem_filter.mpr ⟨mem_univ _,Bool.eq_false_iff.mpr (not_or.mp h).1,
      (reserveList t o (f t)).2 _ e⟩

#print axioms empty
#print axioms next
#print axioms obligated
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
