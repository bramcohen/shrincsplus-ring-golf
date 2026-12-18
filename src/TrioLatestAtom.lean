import TrioLatestBits
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio.Joint (wire Wire)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

namespace Window.Latest

def fitsTicket (g : Gaps) (j : Triple) (a b c : Fin 2) (v : Wire) :=
  triple g v=j ∧
  (g.2.1.val>0 → outgoing v (checkpoints g)=a) ∧
  (g.2.2.val>0 → outgoing v (midPoint g)=b) ∧
  (slack g>0 → outgoing v (latePoint g)=c)

theorem atom (g : Gaps) (h : validGap g) (j : Triple) (a b c : Fin 2) :
    umean Path (fun v => if fitsTicket g j a b c (wire v) then 1 else 0) ≤
      1/(2^33 * 2^slots g) := by
  rw [Trio.Joint.aliasLaw (fun v => if fitsTicket g j a b c v then 1 else 0),umean,Fintype.card_fin]
  simp only [sum_boole,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have ct : (univ.filter (fun v => fitsTicket g j a b c v)).card ≤ Fintype.card (Thin g) := by
    apply card_le_card_of_injOn (thin g) (fun _ _ => mem_univ _)
    intro x hx y hy e
    obtain ⟨p,r,s,t⟩ := (mem_filter.mp hx).2
    obtain ⟨u,w,z,l⟩ := (mem_filter.mp hy).2
    exact thinInj g h x y (p.trans u.symm) (fun k => (r k).trans (w k).symm)
      (fun k => (s k).trans (z k).symm) (fun k => (t k).trans (l k).symm) e
  apply (div_le_div_of_nonneg_right (Nat.cast_le (α:=ℚ) |>.mpr ct) (by positivity : (0:ℚ) ≤ 16*2^44)).trans
  have hk := congrArg (fun z : ℕ => (z:ℚ)) (count g h)
  dsimp at hk
  push_cast at hk
  field_simp
  linarith only [hk]

variable {q : ℕ} (D : Finset (Fin q))
abbrev Pattern := D → Fin 2
def patterns (n : ℕ) : Finset (Pattern D) :=
  if n=0 then {fun _ => 0} else univ \ {fun _ => 0,fun _ => 1}
abbrev Row (n : ℕ) := ↥(patterns D n)
def size (n : ℕ) : ℕ := if n=0 then 1 else 14
theorem rowCard (hD : D.card=4) (n : ℕ) : Fintype.card (Row D n) = size n := by
  change Fintype.card ↥(patterns D n)=_
  rw [Fintype.card_coe,patterns,size]
  obtain ⟨i,hi⟩ := card_pos.mp (show D.card>0 by omega)
  have ne : (fun _ : D => (0:Fin 2)) ≠ (fun _ => 1) :=
    fun h => (by decide : (0:Fin 2) ≠ 1) (congrFun h ⟨i,hi⟩)
  split
  · simp
  rw [card_sdiff_of_subset (subset_univ _),card_univ]
  simp [Pattern,Fintype.card_fun,hD,ne]

abbrev Ticket (g : Gaps) :=
  Triple × Row D g.2.1.val × Row D g.2.2.val × Row D (slack g)

def pass (g : Gaps) (j : Ticket D g) (i : D) (v : Path) :=
  fitsTicket g j.1 (j.2.1.val i) (j.2.2.1.val i) (j.2.2.2.val i) (wire v)

def accepts (g : Gaps) (j : Ticket D g) (B : Fin q → Path) :=
  ∀ i : D, pass D g j i (B i)

theorem ticketRate (hD : D.card=4) (g : Gaps) (hg : validGap g) (j : Ticket D g) :
    umean (Fin q → Path) (fun B => if accepts D g j B then 1 else 0) ≤ (1/(2^33 * 2^slots g):ℚ)^4 := by
  let f (i : Fin q) (v : Path) : ℚ := if hi : i ∈ D then
    (if pass D g j ⟨i,hi⟩ v then 1 else 0) else 1
  have pt (B : Fin q → Path) : (if accepts D g j B then (1:ℚ) else 0) ≤ ∏ i, f i (B i) := by
    split
    · rename_i h
      apply le_of_eq
      symm
      apply prod_eq_one
      intro i _
      by_cases hi : i ∈ D
      · simp [f,hi,h ⟨i,hi⟩]
      simp [f,hi]
    exact prod_nonneg fun i _ => by unfold f; split_ifs <;> norm_num
  apply (umean_mono pt).trans
  rw [Rare.independent]
  have eq : (∏ i : Fin q, if i ∈ D then (1/(2^33 * 2^slots g):ℚ) else 1) =
      (1/(2^33 * 2^slots g):ℚ)^4 := by rw [prod_ite]; simp [hD]
  rw [←eq]
  apply prod_le_prod
  · intro i _
    exact umean_nonneg fun v => by unfold f; split_ifs <;> norm_num
  intro i _
  by_cases hi : i ∈ D
  · simp only [f,dif_pos hi,if_pos hi,pass]
    exact atom _ hg _ _ _ _
  simp [f,hi,umean_const]
#print axioms ticketRate
end Window.Latest
end
end Short2755.Primary.TrioCross
