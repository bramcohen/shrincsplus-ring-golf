import Uniform2754HighSourceOrderedEventOrdWordCheck

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP

def Valid (u : Data) :=
  ∀ t, 7 ≤ t → t ≤ 45 → ∀ a b c, u.check t a b c = true

namespace Valid
variable {u : Data} (ok : Valid u)
include ok

theorem entry {t : Nat} (lo : 7 ≤ t) (hi : t ≤ 45)
    (a b c : Bool) {i : Nat} (h : i < 2049) : u.localCheck t a b c i = true := by
  have hh := ok t lo hi a b c
  simp only [Data.check,Bool.and_eq_true] at hh
  exact allBelow_spec hh.1.1 i h

theorem initial (a b c : Bool) {i : Nat} (h : i < 2049) :
    seed a b i ≤ u.mass 7 a b c i := by
  have e := ok.entry (t:=7) (by decide) (by decide) a b c h
  simp only [Data.localCheck,Bool.and_eq_true] at e
  exact of_decide_eq_true e.1.1.1

theorem back {t : Nat} (lo : 8 ≤ t) (hi : t ≤ 45)
    (b c d : Bool) {i : Nat} (h : i < 2049) : u.back t b c d i = true := by
  have e := ok.entry (by omega) hi b c d h
  simp only [Data.localCheck,Bool.and_eq_true] at e
  simpa [show t ≠ 7 by omega] using e.1.1.1

theorem forward {t : Nat} (lo : 8 ≤ t) (hi : t ≤ 44)
    (a b c : Bool) {i : Nat} (h : i < 2049) : u.forward t a b c i = true := by
  have e := ok.entry (t:=t) (by omega) (by omega) a b c h
  simp only [Data.localCheck,Bool.and_eq_true] at e
  simpa [lo,hi] using e.1.1.2

theorem fits {t : Nat} (lo : 11 ≤ t) (hi : t ≤ 41)
    (a b c : Bool) (ha : t = 11 → a = true) {i : Nat} (h : i < 2049) :
    u.fits t a b c i = true := by
  have e := ok.entry (t:=t) (by omega) (by omega) a b c h
  simp only [Data.localCheck,Bool.and_eq_true] at e
  by_cases ht : t = 11
  · simpa [lo,hi,ha ht] using e.1.2
  · simpa [lo,hi,ht] using e.1.2

theorem moment {t : Nat} (lo : 31 ≤ t) (hi : t ≤ 45)
    (a b c : Bool) {i : Nat} (h : i < 2049) : u.moment t a b c i = true := by
  have e := ok.entry (by omega) hi a b c h
  simp only [Data.localCheck,Bool.and_eq_true] at e
  simpa [lo] using e.2

theorem gamma {t : Nat} (lo : 11 ≤ t) (hi : t ≤ 41) (a b c : Bool) :
    u.gamma t (u.kap t) a b c ≤ limit t := by
  have e := ok t (by omega) (by omega) a b c
  simp only [Data.check,Bool.and_eq_true] at e
  simpa [lo,hi] using e.1.2

theorem tail {t : Nat} (lo : 31 ≤ t) (hi : t ≤ 45) (a b c : Bool) :
    u.gamma t (6*G) a b c ≤ 1000000002200 := by
  have e := ok t (by omega) hi a b c
  simp only [Data.check,Bool.and_eq_true] at e
  simpa [lo] using e.2
end Valid

def product : Nat → Nat
  | 0 => 1
  | n+1 => product n * limit (11+n)

theorem product_bound : product 31 * 1000000 ≤ 1037172 * G^31 := by decide +kernel

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestCert.WordDP
