import Uniform2754OrdinaryHistoryPrefix
import Alias29ContactsPairSweep
import Alias29ContactsDrawAll
import Alias29ContactsPairStep
import Uniform2754OrdinaryHistoryArrivalProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 13000

section
set_option maxHeartbeats 2400000
section
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
section
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {u b k : ℕ} {key : X → Fin u}
    {w : Path} {Z : H → Finset X} {M : H → ℚ} {g : H → Status} {z B : ℚ} {m : Mask}
    {V : (H → Choice) → (H → Fin (radix b)) → ℚ}

theorem pricedLabel (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hz : 1 ≤ z) (hB : 0 ≤ B) (a : Labeling m H) (f : Fin 4 → Bool)
    (mark : (H → Choice) → H → Bool)
    (cap : ∀ r t,V r t ≤ B)
    (cut : ∀ r t,count g r < k+m.card*2 → V r t = 0) :
    (∑ i : Choices g u b f (role a), ∑ t,
      (∏ j,cost (g j) u b (mark (picked i) j) (picked i j)) * V (picked i) t) ≤
      (radix b:ℚ)^Fintype.card H * B/z^k *
        ((1+z/32)^Fintype.card H * (1/64:ℚ)^(m.card*2)) := by
  have zp : 0 < z := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left (factorBound hu old zp.le a f) (by positivity))
  unfold factor
  rw [Fintype.prod_sum,mul_sum]
  apply sum_le_sum
  intro i _
  let r := picked i
  let W := ∏ j,single u b z (role a j) (g j) (r j)
  have nonneg : 0 ≤ W := by
    apply prod_nonneg
    intro j _
    unfold single
    apply mul_nonneg (costPos ..)
    split <;> positivity
  apply le_trans (b:=∑ _ : H → Fin (radix b), B/z^k*W) (sum_le_sum ?_)
  · rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_pow]
    change _ ≤ _ * W
    exact le_of_eq (by ring)
  intro t _
  by_cases e : count g r < k+m.card*2
  · rw [cut r t e,mul_zero]
    positivity
  let C := ∏ j,cost (g j) u b (mark r j) (r j)
  have nn : 0 ≤ C := prod_nonneg (fun _ _ => costPos ..)
  apply (mul_le_mul_of_nonneg_left (cap r t) nn).trans
  have h : C*z^k ≤ W := inflation hz a r (mark r) (not_lt.mp e)
  calc
    C*B = B/z^k*(C*z^k) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

def allowance (q k : ℕ) (m : Mask) (z B : ℚ) :=
  (q.descFactorial (m.card*2):ℚ) * (B/z^k *
    ((1+z/32)^q * (1/64:ℚ)^(m.card*2)))

theorem pricedJoint (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hz : 1 ≤ z) (hB : 0 ≤ B) (f : Fin 4 → Bool) (mark : (H → Choice) → H → Bool)
    (cap : ∀ r t,V r t ≤ B)
    (cut : ∀ r t,count g r < k+m.card*2 → V r t = 0) :
    jointSum g u b f m mark V / (radix b:ℚ)^Fintype.card H ≤
      allowance (Fintype.card H) k m z B := by
  have h := (Paths.limits b).1
  rw [div_le_iff₀ (by positivity)]
  unfold jointSum
  apply le_trans (sum_le_sum (s:=univ) (fun a _ => pricedLabel hu old hz hB a f mark cap cut))
  unfold Labeling allowance
  rw [sum_const,card_univ,Fintype.card_embedding_eq,Fintype.card_prod,Fintype.card_coe,
    Fintype.card_bool,nsmul_eq_mul]
  exact le_of_eq (by ring)
end

variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {u b k : ℕ} {key : X → Fin u}
    {w : Path} {Z : H → Finset X} {M : H → ℚ} {g : H → Status} {z B : ℚ} {m : Mask}
    {V : (H → Choice) → (H → Fin (radix b)) → ℚ}

def kept (k : ℕ) (m : Mask) (g : H → Status)
    (V : (H → Choice) → (H → Fin (radix b)) → ℚ) (r : H → Choice) (t : H → Fin (radix b)) :=
  if count g r < k+m.card*2 then V r t else 0

theorem truncation (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hz : 1 ≤ z) (hB : 0 ≤ B) (f : Fin 4 → Bool) (mark : (H → Choice) → H → Bool)
    (cap : ∀ r t,V r t ≤ B) :
    jointSum g u b f m mark V / (radix b:ℚ)^Fintype.card H ≤
      jointSum g u b f m mark (kept (b:=b) k m g V) / (radix b:ℚ)^Fintype.card H +
        allowance (Fintype.card H) k m z B := by
  let K := kept (b:=b) k m g V
  let T := fun r t => V r t - K r t
  have a (r t) : T r t ≤ B := by
    unfold T K kept
    split
    · simpa only [sub_self] using (show V r t - V r t ≤ B by linarith)
    simpa using cap r t
  have h (r t) (e : count g r < k+m.card*2) : T r t = 0 := by simp [T,K,kept,e]
  have eq : jointSum g u b f m mark T = jointSum g u b f m mark V - jointSum g u b f m mark K := by
    simp only [jointSum,T,mul_sub,sum_sub_distrib]
  have l := pricedJoint hu old hz hB f mark a h
  rw [eq,sub_div] at l
  rw [add_comm]
  exact sub_le_iff_le_add.mp l

theorem bound28 {q : ℕ} (hq : q ≤ 28) (hz : 1 ≤ z) (hB : 0 ≤ B) :
    allowance q k m z B ≤ B*((1+z/32)^28/z^k)*(49/256:ℚ)^m.card := by
  have zp : 0 < z := by linarith
  have p : (q.descFactorial (m.card*2):ℚ) ≤ 28^(m.card*2) := by
    exact_mod_cast (Nat.descFactorial_le_pow q _).trans (Nat.pow_le_pow_left hq _)
  have e : (1+z/32)^q ≤ (1+z/32)^28 := pow_le_pow_right₀ (by linarith) hq
  unfold allowance
  apply le_trans (mul_le_mul p (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right e (by positivity)) (by positivity)) (by positivity) (by positivity))
  apply le_of_eq
  rw [show (49/256:ℚ)^m.card = 28^(m.card*2)*(1/64:ℚ)^(m.card*2) by
    rw [←mul_pow,Nat.mul_comm,pow_mul];norm_num]
  ring

theorem cut16 (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hq : Fintype.card H ≤ 28) (hB : 0 ≤ B) (f : Fin 4 → Bool) (mark : (H → Choice) → H → Bool)
    (cap : ∀ r t,V r t ≤ B) :
    jointSum g u b f m mark V / (radix b:ℚ)^Fintype.card H ≤
      jointSum g u b f m mark (kept (b:=b) 16 m g V) / (radix b:ℚ)^Fintype.card H +
        B*(2/(10:ℚ)^16)*(49/256:ℚ)^m.card := by
  refine (truncation hu old (z:=43) (by norm_num) hB f mark cap).trans (add_le_add le_rfl ?_)
  apply (bound28 hq (by norm_num) hB).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by norm_num) hB) (by positivity)
end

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
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
