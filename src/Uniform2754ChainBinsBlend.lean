import Uniform2754ChainBinsLedger
import Uniform2754ChainHistoryGroupStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
open Finset Contacts Paths Paired.ChainHistory
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 18000
section
variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
abbrev Support (H : Type) := ℕ → (H → Kind) → Prop

def Closed (u : ℕ) (D : Support H) :=
  ∀ b < 11, ∀ s, valid b s → D b s → ∀ (r : H → Paired.Choice),
  (∀ j, r j ∈ choices u b (s j)) →
  (∀ j, ∃ t : Fin 4, tariff u b t (s j) (r j) ≠ 0) →
  (∃ z, Frame.outcome b (fun j => (r j).run) z ≠ 0) →
  D (b+1) (fun j => stepKind (s j) (r j))

omit [DecidableEq H] in
theorem noRow {r : H → Run} {z : H → Fin (radix b)}
    (h : Frame.outcome b r z = 0) (i : ℕ) (V : ℕ → ℚ) :
    row b r z i V = 0 := by
  simp [row,h,bin]

theorem supported {D : Support H} (cl : Closed u D) (hb : b < 11)
    {s : H → Kind} (hs : valid b s) (hd : D b s)
    {G G' : Table H} (e : ∀ s', D (b+1) s' → G s' = G' s')
    (t : H → Fin 4) (i : ℕ) : profile u b s t G i = profile u b s t G' i := by
  unfold profile pricing
  congr 1
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro z _
  let r (j : H) := (choices u b (s j)).get (k j)
  by_cases h : Frame.outcome b (fun j => (r j).run) z = 0
  · dsimp only
    rw [noRow h,noRow h]
  by_cases hp : ∀ j, tariff u b (t j) (s j) (r j) ≠ 0
  · have c := cl b hb s hs hd r (fun _ => List.get_mem ..)
      (fun j => ⟨t j,hp j⟩) ⟨z,h⟩
    dsimp only
    rw [e _ c]
  push Not at hp
  obtain ⟨j,hj⟩ := hp
  have n : (∏ j, tariff u b (t j) (s j) (r j)) = 0 := prod_eq_zero (mem_univ _) hj
  dsimp only
  rw [n,zero_mul,zero_mul]

-- Complete an unobserved row by the mathematical maximum over peaks.
-- These rows are never evaluated by a certificate.
def fill (u : ℕ) (D : Support H) (F : ℕ → Table H) : ℕ → Table H
  | 0 => F 11
  | n+1 => fun s i => if D (11-(n+1)) s then F (11-(n+1)) s i
    else max 0 (univ.sup' univ_nonempty fun t => profile u (11-(n+1)) s t (fill u D F n) i)

def completed (u : ℕ) (D : Support H) (F : ℕ → Table H) (b : ℕ) := fill u D F (11-b)

variable {D : Support H} {F : ℕ → Table H}
theorem unfoldAt (hb : b < 11) (s : H → Kind) (i : ℕ) :
    completed u D F b s i = if D b s then F b s i else
      max 0 (univ.sup' univ_nonempty fun t => profile u b s t (completed u D F (b+1)) i) := by
  unfold completed
  rw [show 11-b = 11-(b+1)+1 by omega,fill,show 11-(11-(b+1)+1) = b by omega]

theorem onSupport (u : ℕ) (F : ℕ → Table H) (hb : b ≤ 11) (s : H → Kind) (hd : D b s) :
    completed u D F b s = F b s := by
  rcases hb.eq_or_lt with h|h
  · subst b; rfl
  funext i
  rw [unfoldAt h,if_pos hd]

structure SparseReceipt (u : ℕ) (D : Support H) (F : ℕ → Table H) : Prop where
  root : ∀ K : Finset H, D 0 (fun j => kind 0 (Paired.rootGroup K j))
  closed : Closed u D
  nz : ∀ b ≤ 11, ∀ s j, 0 ≤ F b s j
  step : ∀ b < 11, ∀ s, valid b s → D b s → ∀ t i, i ≤ 65 → profile u b s t (F (b+1)) i ≤ F b s i
  last : ∀ g i, i ≤ 65 → endCost (tightPrice g) (Fintype.card H) (count g) unitScale i /
    unitScale ≤ F 11 (fun j => kind 11 (g j)) i

theorem complete (h : SparseReceipt u D F) : Receipt u (completed u D F) where
  nz b hb s j := by
    rcases hb.eq_or_lt with l|l
    · subst b; exact h.nz _ le_rfl s j
    rw [unfoldAt l]
    split
    · exact h.nz b hb s j
    exact le_max_left ..
  step b hb s hs t i hi := by
    rw [unfoldAt hb]
    split
    · rename_i hd
      rw [supported h.closed hb hs hd (onSupport u F hb) t i]
      exact h.step b hb s hs hd t i hi
    exact (le_sup' (fun t => profile u b s t (completed u D F (b+1)) i) (mem_univ t)).trans
      (le_max_right ..)
  last := h.last

theorem sameRate (h : SparseReceipt u D F) (i : ℕ) :
    rate u (completed u D F) i = rate u F i := by
  unfold rate numerator
  congr 1
  exact sum_congr rfl fun K _ => by rw [onSupport u F (by decide : 0 ≤ 11) _ (h.root K)]

#print axioms complete
#print axioms sameRate
end

variable {H : Type} [Fintype H] [DecidableEq H] {u b : ℕ}
  {D : Support H} {F G : ℕ → Table H}

theorem profileMono {X Y : Table H} (e : ∀ s i, X s i ≤ Y s i)
    (s : H → Kind) (t : H → Fin 4) (i : ℕ) :
    profile u b s t X i ≤ profile u b s t Y i := by
  unfold profile pricing
  refine div_le_div_of_nonneg_right (sum_le_sum fun k _ => sum_le_sum fun z _ => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (rowMono _ _ _ _ _ _ (fun j _ => e _ j))
    (prod_nonneg fun _ _ => Group.tariffPos ..)

def blend (D : Support H) (F G : ℕ → Table H) (b : ℕ) : Table H :=
  fun s j => if D b s then min (F b s j) (G b s j) else G b s j

omit [Fintype H] [DecidableEq H] in
theorem blendLe (D : Support H) (F G : ℕ → Table H) (b : ℕ) (s : H → Kind) (j : ℕ) :
    blend D F G b s j ≤ G b s j := by
  unfold blend
  split
  · exact min_le_right ..
  exact le_rfl

omit [Fintype H] [DecidableEq H] in
theorem memoLe (F G : ℕ → Table H) {s : H → Kind} (h : D b s) (j : ℕ) :
    blend D F G b s j ≤ F b s j := by rw [blend,if_pos h];exact min_le_left ..

omit [Fintype H] [DecidableEq H] in
theorem blendSymm (sym : ∀ e : Equiv.Perm H, ∀ s, D b (s ∘ e) ↔ D b s)
    (f : Group.Symm (F b)) (g : Group.Symm (G b)) : Group.Symm (blend D F G b) := by
  intro e s
  funext j
  simp only [blend,sym e s,f e s,g e s]

omit [Fintype H] [DecidableEq H] in
theorem blendPos (f : ∀ s, D b s → ∀ i, 0 ≤ F b s i) (g : ∀ s i, 0 ≤ G b s i)
    (s : H → Kind) (i : ℕ) : 0 ≤ blend D F G b s i := by
  unfold blend
  split
  · rename_i h
    exact le_min (f s h i) (g s i)
  exact g s i

-- A checked scalar table covers all states, including every overflow.
-- The detailed table is priced only where the solver evaluated it.
structure Memo (u : ℕ) (D : Support H) (F G : ℕ → Table H) : Prop where
  scalar : Receipt u G
  root : ∀ K : Finset H, D 0 (fun j => kind 0 (Paired.rootGroup K j))
  nz : ∀ b ≤ 11, ∀ s, D b s → ∀ i, 0 ≤ F b s i
  symm : ∀ b ≤ 11, Group.Symm (blend D F G b)
  rows : ∀ b < 11, ∀ s, valid b s → D b s → ∀ i, i ≤ 65 →
    ∃ R, Group.Cover u b s (blend D F G (b+1)) i R ∧ Group.total u b s R ≤ F b s i
  last : ∀ g, D 11 (fun j => kind 11 (g j)) → ∀ i, i ≤ 65 →
    endCost (tightPrice g) (Fintype.card H) (count g) unitScale i / unitScale ≤ F 11 (fun j => kind 11 (g j)) i

theorem checked (a : Memo u D F G) : Receipt u (blend D F G) where
  nz b hb := blendPos (a.nz b hb) (a.scalar.nz b hb)
  step b hb s hs t i hi := by
    have e := (profileMono (u:=u) (b:=b) (blendLe D F G (b+1)) s t i).trans
      (a.scalar.step b hb s hs t i hi)
    rw [blend]
    split
    · rename_i h
      obtain ⟨R,c,p⟩ := a.rows b hb s hs h i hi
      refine le_min ((Group.toRows (a.symm _ hb) ?_ c t).trans p) e
      exact blendPos (a.nz _ hb) (a.scalar.nz _ hb)
    exact e
  last g i hi := by
    rw [blend]
    split
    · rename_i h
      exact le_min (a.last g h i hi) (a.scalar.last g i hi)
    exact a.scalar.last g i hi

theorem rateLe (a : Memo u D F G) (i : ℕ) : rate u (blend D F G) i ≤ rate u F i := by
  unfold rate numerator
  refine div_le_div_of_nonneg_right (sum_le_sum fun K _ => ?_) (by positivity)
  exact mul_le_mul_of_nonneg_left (memoLe F G (a.root K) i) (by positivity)

def combine (D : Fin 3 → (i : Fin 28) → Support (Fin (i.val+1))) (F G : Plan) : Plan :=
  fun k i => blend (D k i) (F k i) (G k i)

theorem costLe {E : Fin 3 → (i : Fin 28) → Support (Fin (i.val+1))} {P Q : Plan}
    (ok : ∀ k i, Memo (Event.width k) (E k i) (P k i) (Q k i)) (j : ℕ) :
    paid (combine E P Q) j ≤ paid P j := by
  apply Ledger2754.mono
  apply tableMono
  intro k i
  exact mul_le_mul_of_nonneg_left (rateLe (ok k i) j) (Load.capPos k)
theorem pooledMemo {E : Fin 3 → (i : Fin 28) → Support (Fin (i.val+1))} {P Q : Plan}
    (ok : ∀ k i, Memo (Event.width k) (E k i) (P k i) (Q k i))
    {lo hi direct : ℚ} (price : paid P 16 ≤ direct)
    (h : Ledger2754.ClosedHigh.Screened lo hi) (low : lo ≤ 4980) (high : hi ≤ 2731)
    (pool : 151/138*(lo+hi)+direct ≤ 1945384271/10^5) :
    ∃ room, Ledger2754.Fits room ∧ 0 ≤ room + Draw2754.gain :=
  pooled (P:=combine E P Q) (fun k i => checked (ok k i)) ((costLe ok 16).trans price) h low high pool
#print axioms checked
#print axioms costLe
#print axioms pooledMemo
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins
