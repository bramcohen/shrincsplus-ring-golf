import SignLogCapMomentCylinder2752

/-! Replay an actual fresh labelled prefix in the adaptive exchange.
See docs/reduction/SharedOrdinalTapeReplay2752.md. -/

namespace Alias29.U2752.LogCap.Price
set_option autoImplicit false
set_option maxHeartbeats 2000000

inductive RequestPrefix {Q I : Type} (ask : ℕ → List (BitVec 256) → Option (Q × I))
    (z : Q → BitVec 256) : List (Q × I) → Prop
  | nil : RequestPrefix ask z []
  | snoc {xs : List (Q × I)} {q : Q} {idx : I} :
      RequestPrefix ask z xs →
      ask xs.length (xs.map (fun x => z x.1)) = some (q,idx) →
      q ∉ xs.map Prod.fst →
      idx ∉ xs.map Prod.snd →
      RequestPrefix ask z (xs ++ [(q,idx)])

namespace RequestPrefix

variable {Q I : Type} [DecidableEq Q] [DecidableEq I]
    {ask : ℕ → List (BitVec 256) → Option (Q × I)}
    {z : Q → BitVec 256} {xs : List (Q × I)}

theorem state (prefix : RequestPrefix ask z xs) (ω : I → BitVec 256) :
    let st := coupleRun ask xs.length (z,ω)
    st.stopped = false ∧ st.hist = xs.map (fun x => z x.1) ∧
      st.usedQ = (xs.map Prod.fst).reverse ∧ st.usedI = (xs.map Prod.snd).reverse := by
  induction prefix with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | @snoc xs q idx _ req freshQ freshI ih =>
    let st := coupleRun ask xs.length (z,ω)
    obtain ⟨running,hist,usedQ,usedI⟩ := ih
    have request : ask xs.length st.hist = some (q,idx) := by rw [hist]; exact req
    have newQ : q ∉ st.usedQ := by rw [usedQ,List.mem_reverse]; exact freshQ
    have newI : idx ∉ st.usedI := by rw [usedI,List.mem_reverse]; exact freshI
    have value : st.z q = z q := (coupleRun_unused ask z ω xs.length).1 q newQ
    have length : (xs ++ [(q,idx)]).length = xs.length + 1 := by simp
    simp only [length,coupleRun]
    change (coupleStep ask xs.length st).stopped = _ ∧ (coupleStep ask xs.length st).hist = _ ∧
      (coupleStep ask xs.length st).usedQ = _ ∧ (coupleStep ask xs.length st).usedI = _
    change st.stopped = false at running
    simp [coupleStep,running,request,newQ,newI,value,hist,usedQ,usedI,List.reverse_append]

theorem exchanged (prefix : RequestPrefix ask z xs) (ω : I → BitVec 256)
    {T : ℕ} (enough : xs.length ≤ T) {a : Q × I} (mem : a ∈ xs) :
    (ordinalCouple ask T (z,ω)).2 a.2 = z a.1 ∧
      (ordinalCouple ask T (z,ω)).1 a.1 = ω a.2 := by
  induction prefix with
  | nil => cases mem
  | @snoc xs q idx pre req freshQ freshI ih =>
    have length : (xs ++ [(q,idx)]).length = xs.length + 1 := by simp
    rw [length] at enough
    rcases List.mem_append.mp mem with old | fresh
    · exact ih (Nat.le_of_succ_le enough) old
    · have same := List.mem_singleton.mp fresh
      subst a
      obtain ⟨running,hist,usedQ,usedI⟩ := pre.state ω
      have request : ask xs.length (coupleRun ask xs.length (z,ω)).hist = some (q,idx) := by
        rw [hist]
        exact req
      have newQ : q ∉ (coupleRun ask xs.length (z,ω)).usedQ := by rw [usedQ,List.mem_reverse]; exact freshQ
      have newI : idx ∉ (coupleRun ask xs.length (z,ω)).usedI := by rw [usedI,List.mem_reverse]; exact freshI
      exact ordinalCouple_active_eq ask enough z ω running request newQ newI

end RequestPrefix

#print axioms RequestPrefix.state
#print axioms RequestPrefix.exchanged

end Alias29.U2752.LogCap.Price
