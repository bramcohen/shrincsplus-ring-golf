import TrackReserve
namespace Short2755.Primary.Trio.Track
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
attribute [local irreducible] edge Joint.read wire lowPos lastBit roll trace profile token

theorem noEnd (x : Phys) (v : Path) (t : taps x v 43=none) :
    profile x (trace x v) = truncated x v 43 := by
  have u : taps x v = strip v (liftPath x) 43 := by
    funext n
    by_cases e : n=43
    · subst n
      rw [t,strip,if_neg (fun a => (Nat.lt_irrefl 43) a.1)]
    · simp only [taps,strip,e,false_and,or_false]
  rw [profile,trace,truncated,cutStart]
  simp only [u]

theorem aliasMass (x : Phys) (v : Path) (y b : ℕ) (a : echo x v=some (y,b)) :
    law (token x v) ≤ umean Path (fun w =>
      if realizes w (truncated x v 43) ∧ Joint.terminal w y b then 1 else 0) := by
  apply umean_mono
  intro w
  unfold atomCost
  split
  · rename_i h
    rw [token,token] at h
    have e : trace x w=trace x v := congrArg Subtype.val h
    have m := traceReal x w
    have q : echo x w = echo x v := by
      have r := congrArg Trace.endAlias e
      rw [trace,trace] at r
      exact r
    rw [e,noEnd x v (echoReal x v a).2] at m
    rw [if_pos ⟨m,(echoReal x w (q.trans a)).1⟩]
  · split <;> norm_num

theorem representative (x : Phys) (v : Path) : realizes v (truncated x v 43) := by
  apply prefixMarks
  intro n a e
  rw [strip] at e
  split at e
  · exact Option.some.inj e
  · contradiction

theorem echoClass (x : Phys) (v : Path) (y b : ℕ) (a : echo x v=some (y,b)) :
    y=wanted x ∨ y=other x := by
  rw [echo] at a
  split_ifs at a <;> first | contradiction | exact .inl (Prod.mk.inj (Option.some.inj a)).1.symm |
    exact .inr (Prod.mk.inj (Option.some.inj a)).1.symm

theorem ordinaryLast (x : Phys) (v : Path) (hy : 0<wanted x ∧ wanted x<2048)
    (hz : 0<other x ∧ other x<2048) (a : echo x v ≠ none) :
    ((truncated x v 43).same=false ∧ (truncated x v 43).marks=[] ∧
      (truncated x v 43).rest=2^44) ∨
    (∃ n j, n+1+j=43 ∧ 7≤j ∧ touch (edge v n) (edge (liftPath x) n) ∧
      (∀ i, n < i → i<43 → ¬touch (edge v i) (edge (liftPath x) i)) ∧
      (truncated x v 43).rest=2*2^j ∧ (truncated x v 43).marks ≠ []) := by
  rcases trailing (strip v (liftPath x) 43) 0 0 44 with e|⟨n,l,r,t,u,m,s⟩
  · left
    have allNone : strip v (liftPath x) 43 = fun _ => none := by
      funext n
      by_cases k : n<44
      · exact e.2 _ (by omega) k
      · exact if_neg (fun h => k (by omega))
    have empty (k i j : ℕ) : (scan (fun _ => none) i j k).marks=[] := by
      induction k generalizing i j with
      | zero => rfl
      | succ k ih => simp only [scan,ih]
    refine ⟨?_,?_,e.1⟩
    · change cutStart x v=false
      by_contra! h
      have sh := (sameZero v (liftPath x)).mpr ((sameFlag x v).mp (by cases q : cutStart x v <;> simp [q] at h ⊢))
      have q := e.2 0 (by decide) (by decide)
      rw [strip,if_pos ⟨by decide,Or.inl sh⟩] at q
      contradiction
    · rw [truncated,pattern,allNone]; exact empty _ _ _
  · have z : n<43 ∧ touch (edge v n) (edge (liftPath x) n) := by
      by_contra d
      exact t (if_neg d)
    have old : n<36 := by
      by_contra! h
      exact a (noJointAlias v x n (42-n) (by omega) (by omega) z.2 hy hz)
    right
    refine ⟨n,42-n,by omega,by omega,z.2,?_,?_,m⟩
    · intro i hi k b
      have q := u i hi (by omega)
      rw [strip,if_pos ⟨k,b⟩] at q
      contradiction
    · rw [truncated,pattern]; simp only
      rw [s,show 0+44-n-1=42-n+1 by omega,pow_succ,mul_comm]
#print axioms ordinaryLast
#print axioms aliasMass
end
end Short2755.Primary.Trio.Track
