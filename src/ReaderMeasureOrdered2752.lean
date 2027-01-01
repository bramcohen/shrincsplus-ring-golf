import Uniform2752ReaderProgram

/-! A placed ordered program is fed its distinguished words.
See ReaderMeasureSpace2752, Chain complement stability. -/
namespace Uniform2752.Reader.Prep.Measure.Chain
open ShrincsGolf OracleComp Uniform2752.Reader.Program
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

abbrev Table := Query → BitVec 256
variable {β : Type} (cls : Query → Option ℕ) (w : ℕ → BitVec 256)

def Fed (x : Table) (qs : List Query) :=
  ∀ q ∈ qs, ∀ j, cls q = some j → x q = w j

theorem same (x y : Table) (p : OracleComp HashSpec β)
    (fx : Fed cls w x (queryList x p)) (fy : Fed cls w y (queryList y p))
    (off : ∀ q ∈ queryList x p, cls q = none → x q = y q) :
    queryList x p = queryList y p := by
  induction p using OracleComp.inductionOn with
  | pure b => rfl
  | query_bind q f ih =>
    rw [queryList_cons] at fx fy off
    have e : x q = y q := by
      cases h : cls q with
      | none => exact off q (by simp) h
      | some j => exact (fx q (by simp) j h).trans (fy q (by simp) j h).symm
    rw [← e] at fy
    rw [queryList_cons,queryList_cons,← e]
    exact congrArg (List.cons q) (ih (x q)
      (fun r hr => fx r (List.mem_cons_of_mem _ hr))
      (fun r hr => fy r (List.mem_cons_of_mem _ hr))
      (fun r hr => off r (List.mem_cons_of_mem _ hr)))

variable (dflt : Query) (p : OracleComp HashSpec β) (n : ℕ)
    (ord : ∀ x, Ordered cls 0 (queryList x p))
    (len : ∀ x, (classified cls (queryList x p)).length = n)

theorem fed (x : Table)
    (hw : ∀ j, j < n → x ((ofProgram cls dflt p n ord len).d0 j) = w j) :
    let z := (ofProgram cls dflt p n ord len).placeUpTo n x
    Fed cls w z (queryList z p) := by
  intro z q hq j hj
  have h : q ∈ classified cls (queryList z p) :=
    List.mem_filter.mpr ⟨hq,by simp [hj]⟩
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp h
  have atK : (classified cls (queryList z p))[k]? = some q := by
    rw [List.getElem?_eq_getElem hk,eq]
  have idx := ordered_get cls _ 0 k q (ord z) atK
  rw [hj,Nat.zero_add] at idx
  have jk : j = k := Option.some.inj idx
  subst k
  rw [len] at hk
  have addr : (ofProgram cls dflt p n ord len).tp j z = q := by
    rw [ofProgram_tp,kth,atK] <;> rfl
  exact (congrArg z addr.symm).trans
    (((ofProgram cls dflt p n ord len).placed_tp x j hk).trans (hw j hk))

#print axioms same
#print axioms fed
end
end Uniform2752.Reader.Prep.Measure.Chain
