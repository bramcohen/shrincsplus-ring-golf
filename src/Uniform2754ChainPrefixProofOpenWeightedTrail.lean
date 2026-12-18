import Uniform2754ChainPrefixProofOpenWeighted
import Uniform2754ChainRepairGapPairs
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 120000000
set_option maxRecDepth 50000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace GapEdges.Weighted


variable {D : Band (Mark (Fin n))} {l r u g : ℤ} {xs ys : Demand n}

theorem trailLower (e : D.Trail g u l r xs) (gap : g ≤ 6) (start : 0 ≤ r)
    (cost : ∀ a, D.allowed a → hop a.i (D.left a) (D.right a)) :
    steps u ≤ steps r + 2*xs.length ∧
    ∀ z ∈ xs, z.i = 10 → steps u < steps r + 2*xs.length := by
  induction e with
  | done => simp
  | @take l r a xs m _ _ ih =>
    have low := m.2.1
    have hi := m.2.2
    have ih' := ih (by omega)
    have c := cost a m.1
    let b := max 0 (D.left a-6)
    have q : b ≤ r := by unfold b; omega
    have p := c (r-b).toNat (by dsimp only [b] at *;omega)
    change steps (D.right a) ≤ steps (b+↑(r-b).toNat)+(if a.i=10 then 1 else 2) at p
    rw [show b+↑(r-b).toNat=r by omega] at p
    rw [List.length_cons]
    constructor
    · split at p <;> omega
    intro z hz h
    rcases List.mem_cons.mp hz with rfl|m
    · simp only [h,if_true] at p;omega
    have := ih'.2 z m h
    split at p <;> omega

theorem shortHops {f : FrameOf} {p : Tapes (Fin n)} {t : ℕ} (a : Mark (Fin n))
    (m : (profile f p t 11).allowed a) :
    hop a.i (Cover.L 11 a.i a.x) (Cover.R 11 a.i a.x) ∧ hop a.i (2048-Cover.R 11 a.i a.x) (2048-Cover.L 11 a.i a.x) := by
  have hx : 0 ≤ a.x := m.2.1
  have hy : a.x ≤ size a.i := m.2.2.1
  have e : a.x.toNat ≤ 2^a.i := by
    have d : (a.x.toNat:ℤ) ≤ (2:ℤ)^a.i := by rw [Int.toNat_of_nonneg hx];exact hy
    exact_mod_cast d
  have c := bothHops a.i m.1 a.x.toNat e
  rw [Int.toNat_of_nonneg hx] at c
  exact c

theorem shortMinimum {f : FrameOf} {p : Tapes (Fin n)} {t : ℕ} {y : ℤ}
    (e : Split f p t y g xs ys) (hg : g ≤ 6) (r : Regular (xs++ys)) (hn : n ≤ 6)
    (len : xs.length + ys.length ≤ n+2) : False := by
  have h := trailLower e.before (by omega) le_rfl (fun a m => (shortHops (f:=f) (p:=p) (t:=t) a m.1).1)
  have k := trailLower e.after hg le_rfl (fun a m => (shortHops (f:=f) (p:=p) (t:=t) a m.1).2)
  have z : steps 0 = 0 := by decide +kernel
  have start := e.start
  have stop := e.bound
  have pos := e.pos
  have b := endCost g.toNat (by omega) (by omega) y.toNat (by omega)
  rw [Int.toNat_of_nonneg start,Int.toNat_of_nonneg (by omega : 0 ≤ g)] at b
  have none : ∀ a ∈ xs++ys, a.i ≠ 10 := by
    intro a ma ha
    rcases List.mem_append.mp ma with m|m
    · have := h.2 a m ha;omega
    · have := k.2 a m ha;omega
  have es : seen (xs++ys) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro v hv
    have ev := (r.matching.2.2 v hv).1
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp (r.subset hv))
    exact none a m ev
  have card := congrArg Finset.card r.firsts
  rw [es,sdiff_empty,card_image_of_injOn r.headInj,List.toFinset_card_of_nodup r.nd,
    List.length_map,List.length_append] at card
  have le := card_le_univ (owners (xs++ys))
  rw [Fintype.card_fin] at le
  omega
#print axioms shortMinimum
end GapEdges.Weighted
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
