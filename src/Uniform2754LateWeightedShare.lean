import Mathlib.Tactic.Eval
import Uniform2754LateWeightedInitial

/-! At fixed width and date, a plan checked at a larger load also supplies
an upper estimate at every smaller load. Use the larger slot budget in
the transition sum and the actual load in the initial binomial average. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

def atLoad (r : Row) (n : ℕ) : Row := {r with lanes := n}

variable {n : ℕ}
variable {A : Tariff} {D E : Grid} {s u : State} {r : Row} {t d i : ℕ}
  {z R v e : ℚ}

theorem stage_pay_load (hn : n ≤ r.lanes) (le : t ≤ r.last) (h : Valid (atLoad r n) t s)
    (tail : (stage A r t D s d).Tail z R) (hv : 0 ≤ v) (he : 0 ≤ e)
    (ck : (stage A r t D s d).Checked v e i) (hl : E.L = D.L*(1+e)) :
    mix s.center (quote (atLoad r n) t s d (value A (atLoad r n) (t+1) D)) ≤
      common A r t E s * (R^(s.center-5)*v) := by
  have ok : A.Good := tail.ok
  have gd : D.Good := tail.gd
  refine (full_sum (r := atLoad r n) ok gd le h
    ((Nat.sub_le_sub_right hn s.busy).trans (stage_size A r t D s d)) d).trans ?_
  change common A r t D s * ((stage A r t D s d).full (stage A r t D s d).slots).eval
    (min (inactive r t s) (stage A r t D s d).slots : ℕ) ≤ _
  unfold common stamp
  rw [hl,←mul_assoc _ _ (D.L^_),←mul_assoc _ _ ((D.L*(1+e))^_),
    mul_assoc _ (D.L^_),mul_assoc _ ((D.L*(1+e))^_)]
  have nn : 0 ≤ (if t < r.start then (1:ℚ) else A.U^s.count) := by
    have := ok.u
    split <;> positivity
  exact mul_le_mul_of_nonneg_left (tail.pay hv he ck (inactive r t s))
    (mul_nonneg (mul_nonneg ok.c (tags_nn ok _)) nn)

namespace Plan

variable {P : Plan}

theorem Pass.local_load (hn : n ≤ r.lanes) (h : P.Pass A r t D) (ok : A.Good) (gd : D.Good)
    (le : t ≤ r.last) (hv : Valid (atLoad r n) t u) (hd : Run t u d) :
    let s := u.reset r t
    mix s.center (quote (atLoad r n) t s d (value A (atLoad r n) (t+1) D)) ≤
      value A (atLoad r n) t (P.grid A r t D) {u with marks := {}} d := by
  let s := u.reset r t
  let B := stage A r t D s d
  have tail : B.Tail P.shift P.ratio := ⟨⟨ok,gd⟩,h.ratio,h.cap,h.growth⟩
  have same : s.center = u.center ∧ s.pending = u.pending ∧ seen r t s = seen r t u := by
    unfold s State.reset
    split <;> exact ⟨rfl,rfl,rfl⟩
  obtain ⟨k,p,f⟩ := same
  have ck : B.Checked (P.cell (min u.center 5) u.pending d (seen r t u)) P.step
      (P.vertex (min u.center 5) u.pending d (seen r t u)) := by
    simp only [B,stage,Stage.Checked,Stage.slots,Stage.capK,Stage.atK,k,p,f]
    exact h.check _ (min_le_right _ _) _ _ _ (eligible (r := atLoad r n) hv hd)
  refine (stage_pay_load (r := r) (s := s) (E := P.grid A r t D) hn le hv.reset tail
    (h.cell _ (min_le_right _ _) _ _ _) h.step ck rfl).trans ?_
  refine reset_pay (r := r) (u := u) (d := d) (v := P.ratio^(s.center-5) *
    P.cell (min u.center 5) u.pending d (seen r t u)) ok (h.good ok gd) (show u.reset r t = s from rfl) ?_
  rw [k]
  exact le_rfl

end Plan

variable {P : ℕ → Plan}

theorem CheckedRow.upper_load (hn : n ≤ r.lanes) (h : CheckedRow A r P) (ok : A.Good) :
    Upper (atLoad r n) (estimate A (atLoad r n) (series A r P)) := by
  refine ⟨fun t _ d => value_nn ok (series_good ok h t) d,?_⟩
  intro t le s hs d hd
  unfold estimate
  rw [series_eq (r := r) (A := A) (P := P) le]
  exact (h t le).local_load (r := r) hn ok (series_good ok h (t+1)) le hs hd

namespace Fast

def Shared (F : Factors) (row : Row) (u : ℕ) :=
  ∀ C, (F.val C).Good → ∃ G : ℕ → Grid, G (row.last+1) = Grid.endGrid ∧
    Upper row (estimate (F.val C) row G) ∧ initialPrice row (G 0) ≤ (u : ℚ)/2^256

theorem Suffix.shared {Fct : Factors} {T : Table} {prev : F}
    (h : Suffix Fct r 0 T prev) (hn : n ≤ r.lanes) (cap : ℕ)
    (ck : (T.initial (atLoad r n)).le ((F.ofN cap).divN (2^256))) :
    Shared Fct (atLoad r n) cap := by
  intro C ok
  obtain ⟨Q,eq,pass⟩ := h.witness C ok
  have valid : CheckedRow (Fct.val C) r Q := fun t => pass t (Nat.zero_le _)
  refine ⟨series (Fct.val C) r Q, ?_, valid.upper_load hn ok, ?_⟩
  · simp [series,atLoad,backGrid]
  · rw [←eq,←Table.initial_eq]
    simpa only [F.val_divN,F.val_ofN,Nat.cast_pow,Nat.cast_ofNat] using (F.le_iff _ _).mp ck

theorem Shared.apply {I : Type} {A : Factors} {r : Row} {u : ℕ}
    (bound : Shared A r u) (S : Finset I) (w : I → ℚ) (a h z : I → ℕ)
    (inj : ∀ i ∈ S, ∀ l ∈ S, a i = a l → h i = h l → z i = z l → i = l)
    (C : ℚ) (ok : (A.val C).Good)
    (cap : ∀ i ∈ S, h i + z i ≤ a i → w i ≤ C * A.U.val^(a i) * A.H.val^(h i) * A.Z.val^(z i))
    (cert : Rank.Certificate) (lt : r.last < 44) :
    (∑ i ∈ S, w i * root r (future rankPrice r (a i) (h i) (z i) 0)) ≤ C * ((u:ℚ)/2^256) := by
  obtain ⟨G,done,up,pay⟩ := bound C ok
  exact (grid_bound S w a h z inj ok cap cert lt G done up).trans
    (mul_le_mul_of_nonneg_left pay ok.c)

#print axioms Shared.apply

instance : Lean.ToExpr Recipe where
  toTypeExpr := .const ``Recipe []
  toExpr p := Lean.mkApp3 (.const ``Recipe.mk [])
    (Lean.mkRawNatLit p.excess) (Lean.mkRawNatLit p.tail) (Lean.mkRawNatLit p.data)

private def b90Nat (s : String) (tz : Nat) : Nat :=
  (s.foldl (fun acc c =>
    let n := c.toNat
    let d := if n > 92 then n - 38 else if n > 44 then n - 37 else n - 35
    acc * 89 + d) 0) <<< tz

def decodeRecipes (s : String) : List Recipe :=
  (s.splitOn " ").filterMap fun tok =>
    match tok.splitOn "," with
    | [a, b, tz, d] => some ⟨a.toNat!, b.toNat!, b90Nat d tz.toNat!⟩
    | _ => none

def chainGrid (A : Factors) (r : Row) : ℕ → List Recipe → Table × F
  | _, [] => (Table.last, F.ofN 1)
  | t, P :: Ps =>
    let (D, _) := chainGrid A r (t + 1) Ps
    (P.grid A r t D, P.nextRatio A r t)

def stepOK (A : Factors) (r : Row) (Ps : List Recipe) (t : ℕ) : Bool :=
  match Ps.drop t with
  | [] => true
  | P :: rest =>
    let (D, prev) := chainGrid A r (t + 1) rest
    P.check A r t D prev

theorem suffix_of_steps (A : Factors) (r : Row) (Ps : List Recipe)
    (hlen : Ps.length = r.last + 1)
    (hck : ∀ t : Fin Ps.length, stepOK A r Ps t.val = true) :
    Suffix A r 0 (chainGrid A r 0 Ps).1 (chainGrid A r 0 Ps).2 := by
  suffices ∀ (k : ℕ) (hk : k ≤ Ps.length),
      Suffix A r (Ps.length - k) (chainGrid A r (Ps.length - k) (Ps.drop (Ps.length - k))).1
        (chainGrid A r (Ps.length - k) (Ps.drop (Ps.length - k))).2 by
    simpa using this Ps.length le_rfl
  intro k hk
  induction k with
  | zero =>
    rw [Nat.sub_zero, List.drop_length, hlen]
    exact Suffix.last A r
  | succ k ih =>
    have hlt : Ps.length - (k + 1) < Ps.length := by omega
    have hdrop : Ps.drop (Ps.length - (k + 1)) =
        Ps[Ps.length - (k + 1)] :: Ps.drop (Ps.length - k) := by
      rw [show Ps.length - k = Ps.length - (k + 1) + 1 by omega]
      exact List.drop_eq_getElem_cons hlt
    have hprev := ih (by omega)
    have hstep := hck ⟨Ps.length - (k + 1), hlt⟩
    rw [stepOK, hdrop] at hstep
    rw [hdrop, chainGrid]
    have heq : Ps.length - (k + 1) + 1 = Ps.length - k := by omega
    rw [heq] at hstep ⊢
    exact Suffix.extend Ps[Ps.length - (k + 1)] (by omega) hprev hstep

#print axioms suffix_of_steps
end Fast
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
