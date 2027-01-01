import Uniform2752LargeFirstReadSieveBest

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
open Finset
open Uniform2752InteriorBandSieveShortRef (intervals RES popc images)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

open Uniform2752InteriorBandSieveUpperRef
open Uniform2752InteriorBandSieveExtraGroup (getD_zipWith_max foldl_max_le mxOf_getD)

open Uniform2752InteriorBandSieveBinsRef (gapList)
open Uniform2752InteriorBandSieveShortRef (MAXM MAXG)

def longCost (caps : List ℕ) (e g : ℕ) : ℤ := 4*g - (caps.getD 0 0 / 4 : ℕ) - 4*e

theorem profile_iff {q r m e g : ℕ} {caps : List ℕ} {s : Tail} :
    (g,s) ∈ profilesFor q r caps m e ↔
      m ≤ q ∧ g ∈ gapList m e ∧ ¬ (m ≤ 5 ∧ g ≤ 36) ∧
      small q r m (longCost caps e g) g = some s := by
  rw [profilesFor]
  split
  next h => simp [not_le.mpr h]
  next h =>
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨g',hg',eq⟩
      split at eq
      · contradiction
      next long =>
        obtain ⟨s',hs',es⟩ := Option.map_eq_some_iff.mp eq
        cases es
        exact ⟨not_lt.mp h,List.mem_reverse.mp hg',long,hs'⟩
    · rintro ⟨_,hg,long,hs⟩
      refine ⟨g,List.mem_reverse.mpr hg,?_⟩
      rw [if_neg (show ¬(m ≤ MAXM ∧ g ≤ MAXG) from long)]
      exact Option.map_eq_some_iff.mpr ⟨s,hs,rfl⟩

theorem best_zero {q r m e g : ℕ} {caps : List ℕ} {s : Tail}
    (entry : (g,s) ∈ profilesFor q r caps m e) (n : ℕ) :
    bestZero (profilesFor q r caps m e) g n = levels 0 s := by
  have aux (P : List (ℕ × Tail)) (mem : (g,s) ∈ P)
      (uniq : ∀ u, (g,u) ∈ P → u = s) :
      P.find? (fun a => a.1 == g) = some (g,s) := by
    induction P with
    | nil => simp at mem
    | cons a P ih =>
      obtain ⟨l,u⟩ := a
      by_cases eq : l = g
      · subst l
        have eu := uniq u (by simp)
        simp [eu]
      have tail : (g,s) ∈ P := (List.mem_cons.mp mem).resolve_left (by simp [Ne.symm eq])
      simpa [eq] using ih tail (fun v hv => uniq v (List.mem_cons_of_mem _ hv))
  have eq := aux _ entry (by
    intro u hu
    exact Option.some.inj ((profile_iff.mp hu).2.2.2.symm.trans (profile_iff.mp entry).2.2.2))
  rw [bestZero,eq]

#print axioms best_zero
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Ref
