import Uniform2754WarmReplayMessage
import Uniform2754RimArithmeticScaleFront

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
open _root_.Uniform2754.WarmReplayDigit
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- Exit and survival counts depend only on the selection bit. -/
def selected (p : Pattern) : Pattern := p.map fun s => (s.1,false,false)

private theorem count_selected (i : ℕ) (p : Pattern) (t : Word) (m : ℕ) :
    countMask i (selected p) t m = countMask i p t m := by
  induction p generalizing i m with
  | nil => rfl
  | cons s p ih =>
    change countMask (i+1) (selected p) t (restrict i s t m) = _
    rw [ih,countMask]

private theorem exit_selected (i : ℕ) (p : Pattern) (t : Word) (m : ℕ) :
    exitMask i (selected p) t m = exitMask i p t m := by
  induction p generalizing i m with
  | nil => rfl
  | cons s p ih =>
    have h : (selected p).length = p.length := by simp [selected]
    change (if s.1 then 0 else 2^(selected p).length * (m % 2047)) +
      exitMask (i+1) (selected p) t (restrict i s t m) = _
    rw [h,ih,exitMask]

abbrev Features := List (ℕ × ℕ × ℕ)
abbrev Profile := ℕ × ℕ × Features
abbrev Profiles := List (Profile × ℕ)

def features : ℕ → Pattern → Word → Features
  | _, [], _ => []
  | i, s::p, t =>
    (8 * countMask i [s] t initial + (if s.1 then 0 else 16200),
     16200 + 2^i * exitMask (i+1) p t initial, 2^i * countMask (i+1) p t initial) ::
    features (i+1) p t

def chooseX : Pattern → Features → ℕ
  | s::p, z::zs => (if s.2.1 then z.1 else 0) + (if s.2.2 then z.2.1 else 0) + chooseX p zs
  | _, _ => 0

def chooseY : Pattern → Features → ℕ
  | s::p, z::zs => (if s.2.2 then z.2.2 else 0) + chooseY p zs
  | _, _ => 0

private theorem choose_eq (i : ℕ) (p : Pattern) (t : Word) :
    chooseX p (features i (selected p) t) = fastX i p t ∧
    chooseY p (features i (selected p) t) = fastY i p t := by
  induction p generalizing i with
  | nil => exact ⟨rfl,rfl⟩
  | cons s p ih =>
    have h : selected (s::p) = (s.1,false,false)::selected p := rfl
    have e : [(s.1,false,false)] = selected [s] := rfl
    simp only [h,features,chooseX,chooseY,e,exit_selected,count_selected,(ih (i+1)).1,
      (ih (i+1)).2,fastX,fastY,and_self]

def profiles (p : Pattern) : Profiles :=
  words.map fun z => ((exitMask 0 p z.1 initial,countMask 0 p z.1 initial,features 0 p z.1),z.2)

def project (p : Pattern) (L : Profiles) : List RankAtom :=
  L.map fun z => (z.1.1,z.1.2.1,chooseX p z.1.2.2,chooseY p z.1.2.2,z.2)

theorem project_eq (p : Pattern) : project p (profiles (selected p)) = fastRanks p := by
  simp only [project,profiles,List.map_map,Function.comp_def,exit_selected,count_selected,
    (choose_eq 0 p _).1,(choose_eq 0 p _).2,fastRanks]

/-- The order only determines which equal rows meet. Preservation of the
weighted sum holds even when keys coincide or merge fuel runs out. -/
private def profileKey (p : Profile) : ℕ :=
  p.2.2.foldl (fun a z => (((((a <<< 20) + z.1) <<< 20) + z.2.1) <<< 20) + z.2.2)
    ((p.1 <<< 20) + p.2.1)

private def mergeProfiles : ℕ → Profiles → Profiles → Profiles
  | 0, L, R => L ++ R
  | _+1, [], R => R
  | _+1, L, [] => L
  | n+1, a::L, b::R =>
    if a.1 == b.1 then (a.1,a.2 + b.2) :: mergeProfiles n L R
    else if profileKey a.1 < profileKey b.1 then a :: mergeProfiles n L (b::R)
    else b :: mergeProfiles n (a::L) R

private def profilePairs : List Profiles → List Profiles
  | a::b::t => mergeProfiles 320 a b :: profilePairs t
  | t => t

def tidyProfiles (L : Profiles) :=
  (Nat.rec (motive := fun _ => List Profiles) (L.map fun x => [x])
    (fun _ xs => profilePairs xs) 9).flatten

private def value (L : Profiles) (g : Profile → ℕ) := (L.map fun z => z.2 * g z.1).sum

private theorem value_cons (z : Profile × ℕ) (L : Profiles) (g : Profile → ℕ) :
    value (z::L) g = z.2 * g z.1 + value L g := by simp [value]

private theorem value_append (L R : Profiles) (g : Profile → ℕ) :
    value (L ++ R) g = value L g + value R g := by simp [value]

private theorem value_merge (n : ℕ) (L R : Profiles) (g : Profile → ℕ) :
    value (mergeProfiles n L R) g = value L g + value R g := by
  induction n generalizing L R with
  | zero => rw [mergeProfiles,value_append]
  | succ n ih =>
    cases L with
    | nil => simp [mergeProfiles,value]
    | cons a L =>
      cases R with
      | nil => simp [mergeProfiles,value]
      | cons b R =>
        rw [mergeProfiles]
        split
        next h =>
          simp only [value_cons,ih,add_mul,eq_of_beq h]
          omega
        split <;> simp only [value_cons,ih] <;> omega

private theorem value_pairs (xs : List Profiles) (g : Profile → ℕ) :
    value (profilePairs xs).flatten g = value xs.flatten g := by
  induction xs using profilePairs.induct with
  | case1 a b t ih =>
    simp only [profilePairs,List.flatten_cons,value_append,value_merge,ih,add_assoc]
  | case2 t h => rw [profilePairs]; assumption

private theorem value_tidy (L : Profiles) (g : Profile → ℕ) :
    value (tidyProfiles L) g = value L g := by
  have e (n : ℕ) : value (Nat.rec (motive := fun _ => List Profiles)
      (L.map fun x => [x]) (fun _ xs => profilePairs xs) n).flatten g = value L g := by
    induction n with
    | zero =>
      have h : (L.map fun x => [x]).flatten = L := by induction L <;> simp_all
      exact congrArg (fun xs => value xs g) h
    | succ n ih => exact (value_pairs _ g).trans ih
  exact e 9

theorem tidy_project (p : Pattern) (L : Profiles) (c f B : ℕ) :
    readRanks (project p (tidyProfiles L)) c f B = readRanks (project p L) c f B := by
  have e := value_tidy L (fun z => (z.1+z.2.1*B)^c *
    (chooseX p z.2.2 + chooseY p z.2.2 * B)^f)
  simp only [readRanks,project,List.map_map,Function.comp_def,mul_assoc]
  exact e

def expanded (w : ℕ) (r : ℕ → ℕ → ℕ) (c : ℕ) : ℤ :=
  Int.ofNat (Nat.rec (motive := fun _ => ℕ) 0 (fun f acc =>
    Nat.add (Nat.shiftLeft (Nat.mul (Nat.mul (Nat.factorial 28 / Nat.factorial f)
      (Nat.pow 32400 (28-c-f))) (r c f)) (w*(29*f))) acc) (29-c))

theorem expanded_eq {w : ℕ} {r : ℕ → ℕ → ℕ} {p : Pattern} {L : Profiles}
    (e : tidyProfiles (profiles (selected p)) = L)
    (check : ∀ c f, r c f = score w c f (project p L)) (c : ℕ) :
    expanded w r c = rankPack (2^w) c (ranks p c) := by
  have ok (f B : ℕ) : readRanks (project p L) c f B = packedRanks p c f B := by
    rw [←e,tidy_project,project_eq,readRanks_eq]
  rw [rankPack_eq w c p _ ok]
  simp only [expanded,check,series]
  rfl

#print axioms expanded_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
