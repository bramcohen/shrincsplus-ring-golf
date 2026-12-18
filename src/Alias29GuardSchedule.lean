import Alias29GuardRates
import Alias29ContactsSaturation
import Alias29ContactsQuote
namespace Short2755.Primary.RootGame.Alias29.Saturate
open Finset PhysicalRanks
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 14000
variable {K H : Type} [Fintype K] [Fintype H] [DecidableEq H]
structure Schedule (p : H → ℚ) where
  l : ℕ
  z : ℕ
  h : ℕ
  quiet : ℕ
  cap : h ≤ z
  entries : (univ.toList.map p).Perm (List.replicate quiet 0 ++ (tickets l z h).map prob)

theorem quiet (n : ℕ) (f : ℕ → ℚ) (l : List ℚ) (i : ℕ) :
    run f (List.replicate n 0 ++ l) i = run f l i := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,run,ih]
variable {p : H → ℚ} (a : Schedule p)
def rate (k : ℕ) (sq : Bool) := (amount k a.l a.z a.h sq:ℚ) / (denom*2048^(a.l+a.z))

include a in
theorem valid (j : H) : 0 ≤ p j ∧ p j ≤ 1 := by
  have m := a.entries.mem_iff.mp (show p j ∈ univ.toList.map p from List.mem_map.mpr ⟨j,by simp,rfl⟩)
  rcases List.mem_append.mp m with e|e
  · rw [(List.mem_replicate.mp e).2]; norm_num
  obtain ⟨b,hb,e⟩ := List.mem_map.mp e
  rw [← e]
  simp only [tickets,List.mem_append,List.mem_replicate] at hb
  have hb' : b ≤ 48 := by omega
  unfold prob
  constructor
  · positivity
  · rw [div_le_iff₀ (by norm_num)]
    push_cast
    exact_mod_cast (show b ≤ 1*2048 by omega)
theorem priced (k : ℕ) (sq : Bool) :
    (∑ s ∈ (univ : Finset H).powerset, ((∏ j ∈ s, p j) * (∏ j ∈ univ \ s, (1-p j))) *
       cell k (min 4 s.card) sq) = rate a k sq := by
  rw [atZero p (fun i => cell k i sq),perm _ a.entries,quiet]
  have u : (fun i => cell k (min 4 i) sq) =
      fun i => (cellNum k (min 4 i) sq : ℚ)/denom := by
    funext i
    exact (simpleEq ..).trans (reduced k _ sq (min_le_left _ _))
  let t := tickets a.l a.z a.h
  have v : ∀ l : List ℚ, ∀ i, run (fun r => cell k r sq) l i =
      run (fun r => (cellNum k r sq:ℚ)/denom) l i := by
    intro l
    induction l with
    | nil => exact fun i => congrFun u i
    | cons x l ih => intro i; rw [run,run,ih,ih]
  rw [v,exactNat _ _ (by decide),rate,amount]
  · have len : t.length = a.l+a.z := by have := a.cap; simp [t,tickets]; omega
    have e := agrees (fun r => cellNum k r sq) t 0 (by decide)
    change (numer _ t 0 : ℚ) / (_ * 2048^t.length) = _
    rw [len,← e]
    rfl
  · intro b hb
    simp only [tickets,List.mem_append,List.mem_replicate] at hb
    omega
theorem pair (K : Type) [Fintype K] :
    packedOne (PhysicalRanks.centered K H) (PhysicalRanks.edge K p) ≤ rate a (Fintype.card K) false ∧
    packedPair (PhysicalRanks.centered K H) (PhysicalRanks.edge K p) ≤ rate a (Fintype.card K) true :=
  ⟨(saturatedFirst (K:=K) p (valid a)).trans_eq (priced a _ false),
    (saturatedSecond (K:=K) p (valid a)).trans_eq (priced a _ true)⟩
#print axioms pair
end
end Short2755.Primary.RootGame.Alias29.Saturate
