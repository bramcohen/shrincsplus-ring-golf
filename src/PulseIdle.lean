import PulseKernel
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000


def blank : Plan := (fun _ => .none,none)
theorem idlePulse (d : ℕ) : atD blank d=.none := by unfold atD;split <;> rfl
theorem idleFlag : ¬involves blank := by
  simp [involves,anyPulse,blank,aliasAt,atD]

variable (t : Fin 14)

theorem idleValid (p : Plan) : validRole t Role.idle p ↔ p=blank := by
  constructor
  · rintro ⟨v,r,_⟩
    have no : ¬involves p := by
      intro h
      rw [tapRole,if_pos h] at r
      split at r <;> contradiction
    have e (d) : atD p d=.none := by
      by_contra z
      exact no (Or.inl ⟨d,z⟩)
    apply Prod.ext
    · funext j
      have z := e j.val
      rw [atD,dif_pos j.isLt] at z
      exact z
    · by_cases k : t.val=13
      · have b : ¬hasBit p.2 := fun u => by
          have a := (v.2.2.2.2.1 k).mp u
          simp only [e,feeds,full] at a;simpa using a
        change p.2=none
        cases z : p.2 with
        | none => rfl
        | some pair =>
          by_cases m : pair.1=0
          · exact (b ⟨pair.2,by rw [z,←m]⟩).elim
          exact (no (.inr ⟨pair.1,pair.2,m,z⟩)).elim
      exact v.2.2.2.1 k
  · rintro rfl
    have h : ¬affiliated blank := by simp [affiliated,idlePulse,sharing]
    refine ⟨?_,by rw [tapRole,if_neg h,if_neg idleFlag],by simp⟩
    refine ⟨fun d _ => idlePulse _,?_,?_,fun _ => rfl,?_,?_⟩
    · simp [idlePulse,sharing,feeds]
    · simp [idlePulse]
    · intro _
      rw [idlePulse];simp [blank,hasBit,feeds,full]
    · simp [aliasAt,blank]

theorem idleOutput : ¬outFlag t blank := by
  rw [outFlag];split
  · simp [tipHit,blank]
  · simp [idlePulse,feeds]

theorem idleGrant (w : Word) : emit t blank w=0 := by
  have m (d) : ¬grantFull t blank d := by
    rw [grantFull];split
    · simp [tipHit,blank]
    split
    · rw [opposite,idlePulse];simp [full,blank]
    · simp [idlePulse,full]
  have n (d) : ¬grantWord t blank d := by
    rw [grantWord];split
    · simp [tipHit,blank]
    · simp [idlePulse,offers]
  funext d
  simp [emit,m,n]

theorem idlePrice (seven : Bool) : planPrice seven t blank=1 := by
  have a : rowPrice t blank = 1 := by simp [rowPrice,idlePulse,tokenPrice,sharing]
  rw [planPrice,a]
  simp [tipPrice,hasBit,aliasAt,blank]

theorem idleSuffix (rates : List Rate) (m n : ℕ) :
    poly (rates ++ List.replicate m (1,0)) n = poly rates n := by
  induction rates generalizing n with
  | nil =>
    simp only [List.nil_append]
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [List.replicate_succ]
      change poly (((1,0):Rate)::List.replicate m (1,0)) n = poly [] n
      rw [poly]
      change (1:ℚ)*poly (List.replicate m (1,0)) n + 0*_ = _
      rw [one_mul,zero_mul,add_zero]
      exact ih
  | cons a rates ih =>
    simp only [List.cons_append,poly,ih]

#print axioms idleValid
end
end Short2755.Primary.Trio.Track.Block
