import Uniform2754WarmReplayBasis

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
open _root_.Uniform2754.WarmReplayDigit

def SumEq (w A : ℕ) (T : Moments) (L : Routes) (x : ℕ → ℤ) :=
  ∀ c, x c = packedSum (2^w) A T L c

theorem SumEq.nil {w A : ℕ} {T : Moments} : SumEq w A T [] (fun _ => 0) := by
  intro c
  simp [packedSum]

theorem SumEq.cons {w A : ℕ} {T : Moments} {L : Routes} {x : ℕ → ℤ}
    {p : Pattern} {g : Group} {k : ℕ → ℤ} {m : ℤ}
    (rank : ∀ c, k c = rankPack (2^w) c (ranks p c))
    (msg : m = message (2^w) A T g) (rest : SumEq w A T L x) :
    SumEq w A T ((p,g)::L) (fun c => k c * m + x c) := by
  intro c
  simp only [rank,msg,rest c,packedSum,List.map_cons,List.sum_cons]

theorem sum_append (B : ℤ) (A : ℕ) (T : Moments) (L R : Routes) (c : ℕ) :
    packedSum B A T (L ++ R) c = packedSum B A T L c + packedSum B A T R c := by
  simp [packedSum]

def modulus (w c : ℕ) : ℤ := (2^w)^(29*(29-c))

def Residues (w A : ℕ) (T : Moments) (L : Routes) (n : ℕ) (r : ℕ → ℤ) :=
  ∀ c, c < n → packedSum (2^w) A T L c % modulus w c = r c % modulus w c

theorem Residues.append {w A : ℕ} {T : Moments} {L R : Routes} {n : ℕ} {r s : ℕ → ℤ}
    (a : Residues w A T L n r) (b : Residues w A T R n s) :
    Residues w A T (L ++ R) n (fun c => r c + s c) := by
  intro c hc
  rw [sum_append,Int.add_emod,a c hc,b c hc,← Int.add_emod]

theorem SumEq.checked {w A : ℕ} {T : Moments} {L : Routes} {x r : ℕ → ℤ} {n : ℕ}
    (ok : SumEq w A T L x) (check : ∀ c, c < n → x c % modulus w c = r c) :
    Residues w A T L n r := by
  intro c hc
  rw [←ok c,←check c hc,Int.emod_emod]

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
