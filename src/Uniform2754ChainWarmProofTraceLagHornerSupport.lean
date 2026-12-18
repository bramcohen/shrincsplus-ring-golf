import Uniform2754ChainWarmProofTraceLagHornerExpandRows
import Uniform2754ChainWarmProofTraceLagHornerData
namespace WarmCore.Intake.Light.Lag.Horner
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

theorem distinct {A : Type} {n : ℕ} {f : ℕ → List A}
    (tag : A → ℕ) (get : ∀ i z, z ∈ f i → tag z = i) (each : ∀ i, (f i).Nodup) :
    ((List.range n).flatMap f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => each i, List.nodup_range.imp fun {i j} ne => ?_⟩
  intro z hi hj
  exact ne ((get i z hi).symm.trans (get j z hj))

theorem distinctCohort (q k : ℕ) (W : Occupancy) : (cohort q k W).Nodup := by
  unfold cohort Lag.row
  apply distinct (fun z => z.1.i)
  · intro _ z hz
    simp only [List.mem_flatMap,List.mem_filterMap] at hz
    obtain ⟨_,_,_,_,_,_,_,_,_,_,eq⟩ := hz
    split at eq
    · contradiction
    · exact congrArg (fun w : Point × ℕ => w.1.i) (Option.some.inj eq).symm
  intro i
  apply distinct (fun z => z.1.g)
  · intro _ z hz
    simp only [List.mem_flatMap,List.mem_filterMap] at hz
    obtain ⟨_,_,_,_,_,_,_,_,eq⟩ := hz
    split at eq
    · contradiction
    · exact congrArg (fun w : Point × ℕ => w.1.g) (Option.some.inj eq).symm
  intro g
  apply distinct (fun z => z.1.c)
  · intro _ z hz
    simp only [List.mem_flatMap,List.mem_filterMap] at hz
    obtain ⟨_,_,_,_,_,_,eq⟩ := hz
    split at eq
    · contradiction
    · exact congrArg (fun w : Point × ℕ => w.1.c) (Option.some.inj eq).symm
  intro c
  apply distinct (fun z => z.1.F)
  · intro _ z hz
    simp only [List.mem_flatMap,List.mem_filterMap] at hz
    obtain ⟨_,_,_,_,eq⟩ := hz
    split at eq
    · contradiction
    · exact congrArg (fun w : Point × ℕ => w.1.F) (Option.some.inj eq).symm
  intro F
  apply distinct (fun z => z.1.G)
  · intro _ z hz
    simp only [List.mem_flatMap,List.mem_filterMap] at hz
    obtain ⟨_,_,eq⟩ := hz
    split at eq
    · contradiction
    · exact congrArg (fun w : Point × ℕ => w.1.G) (Option.some.inj eq).symm
  intro G
  refine List.nodup_range.filterMap ?_
  intro a b z ha hb
  dsimp only at ha hb
  split at ha
  · simp at ha
  split at hb
  · simp at hb
  simp only [Option.mem_def] at ha hb
  exact congrArg (fun w : Point × ℕ => w.1.C) (Option.some.inj (ha.trans hb.symm))

theorem cohort_mem {q k : ℕ} {W : Occupancy} {s : Point} {v : ℕ}
    (hz : (s,v) ∈ cohort q k W) :
    s.k = k ∧ s.i+s.g+s.c ≤ q-k ∧ s.F≤s.i ∧ s.G≤s.g ∧ s.C≤s.c ∧
      s.F≤1 ∧ s.G≤1 ∧ s.C≤1 ∧ s.read W = v ∧ v ≠ 0 := by
  simp only [cohort,Lag.row,List.mem_flatMap,List.mem_range,List.mem_filterMap] at hz
  obtain ⟨i,hi,g,hg,c,hc,F,hF,G,hG,C,hC,eq⟩ := hz
  split at eq
  · contradiction
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
  dsimp only
  exact ⟨rfl,by omega,by omega,by omega,by omega,by omega,by omega,by omega,rfl,by assumption⟩

def entriesC (k i g F G n word : ℕ) : List (Point × ℕ) :=
  (List.range (n+1)).flatMap fun c =>
    [(⟨k,i,g,c,F,G,0⟩,mass word c 0),(⟨k,i,g,c+1,F,G,1⟩,mass word c 1)]

def entriesG (k i F n : ℕ) (V : Lines) : List (Point × ℕ) :=
  (List.range V.length).flatMap fun g =>
    let z := V.getD g (0,0)
    entriesC k i g F 0 (n-g) z.1 ++
      (if g<n then entriesC k i (g+1) F 1 (n-g-1) z.2 else [])

def entries (q k : ℕ) (D : Deck) : List (Point × ℕ) :=
  (List.range D.length).flatMap fun i =>
    let z := D.getD i ([],[])
    entriesG k i 0 (q-k-i) z.1 ++ entriesG k (i+1) 1 (q-k-i-1) z.2

#print axioms distinctCohort
#print axioms cohort_mem
