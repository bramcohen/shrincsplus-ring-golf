import Uniform2754LateWeightedSuffix

/-! A checked row gives the same initial bound for every nonnegative
tariff constant. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Fast

def Table.initial (D : Table) (r : Row) :=
  ((List.range (r.lanes+1)).map fun k =>
    ((F.ofN (choose r.lanes k * (r.width-1)^(r.lanes-k))).divN (r.width^r.lanes)).times
      (D.V k false 0 false)).foldr F.plus (F.ofN 0)

theorem Table.initial_eq (D : Table) (r : Row) :
    (D.initial r).val = initialPrice r D.val := by
  unfold Table.initial initialPrice root
  induction List.range (r.lanes+1) with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons,List.map_cons,List.foldr_cons,F.val_plus,List.sum_cons,ih]
    simp [choose_eq,Table.val]

def Bound (A : Factors) (r : Row) (u : ℕ) :=
  ∀ C, (A.val C).Good → ∃ P, CheckedRow (A.val C) r P ∧
    initialPrice r (series (A.val C) r P 0) ≤ (u : ℚ)/2^256

theorem Suffix.bound {A : Factors} {r : Row} {D : Table} {prev : F}
    (h : Suffix A r 0 D prev) (u : ℕ)
    (ck : (D.initial r).le ((F.ofN u).divN (2^256))) : Bound A r u := by
  intro C ok
  obtain ⟨P,eq,pass⟩ := h.witness C ok
  refine ⟨P,fun t => pass t (Nat.zero_le _),?_⟩
  rw [←eq,←Table.initial_eq]
  simpa only [F.val_divN,F.val_ofN,Nat.cast_pow,Nat.cast_ofNat] using (F.le_iff _ _).mp ck

theorem Bound.apply {I : Type} {A : Factors} {r : Row} {u : ℕ}
    (bound : Bound A r u) (S : Finset I) (w : I → ℚ) (a h z : I → ℕ)
    (inj : ∀ i ∈ S, ∀ l ∈ S, a i = a l → h i = h l → z i = z l → i = l)
    (C : ℚ) (ok : (A.val C).Good)
    (cap : ∀ i ∈ S, h i + z i ≤ a i → w i ≤ C * A.U.val^(a i) * A.H.val^(h i) * A.Z.val^(z i))
    (cert : Rank.Certificate) (lt : r.last < 44) :
    (∑ i ∈ S, w i * root r (future rankPrice r (a i) (h i) (z i) 0)) ≤ C * ((u:ℚ)/2^256) := by
  obtain ⟨P,ck,pay⟩ := bound C ok
  exact (weighted_bound S w a h z inj ok cap cert lt ck).trans
    (mul_le_mul_of_nonneg_left pay ok.c)

#print axioms Bound.apply
end Fast
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
