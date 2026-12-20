import Uniform2754HighSourceOrderedEventOrdForestMoment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 10000

def valid (a : Input) := a.passes && a.checks
def verified (i : Fin 15) :=
  valid ⟨i,false,0⟩ && valid ⟨i,false,6⟩ && valid ⟨i,true,0⟩ &&
  valid ⟨i,true,6⟩ && valid ⟨i,true,7⟩ && valid ⟨i,true,8⟩ && valid ⟨i,true,9⟩

private theorem d30c0 : valid ⟨0,false,0⟩ = true := by decide +kernel
private theorem d30c1 : valid ⟨0,false,6⟩ = true := by decide +kernel
private theorem d30c2 : valid ⟨0,true,0⟩ = true := by decide +kernel
private theorem d30c3 : valid ⟨0,true,6⟩ = true := by decide +kernel
private theorem d30c4 : valid ⟨0,true,7⟩ = true := by decide +kernel
private theorem d30c5 : valid ⟨0,true,8⟩ = true := by decide +kernel
private theorem d30c6 : valid ⟨0,true,9⟩ = true := by decide +kernel

theorem date30 : verified 0 = true := by
  simp only [verified,d30c0,d30c1,d30c2,d30c3,d30c4,d30c5,d30c6,Bool.and_self]

private theorem d31c0 : valid ⟨1,false,0⟩ = true := by decide +kernel
private theorem d31c1 : valid ⟨1,false,6⟩ = true := by decide +kernel
private theorem d31c2 : valid ⟨1,true,0⟩ = true := by decide +kernel
private theorem d31c3 : valid ⟨1,true,6⟩ = true := by decide +kernel
private theorem d31c4 : valid ⟨1,true,7⟩ = true := by decide +kernel
private theorem d31c5 : valid ⟨1,true,8⟩ = true := by decide +kernel
private theorem d31c6 : valid ⟨1,true,9⟩ = true := by decide +kernel

theorem date31 : verified 1 = true := by
  simp only [verified,d31c0,d31c1,d31c2,d31c3,d31c4,d31c5,d31c6,Bool.and_self]

private theorem d32c0 : valid ⟨2,false,0⟩ = true := by decide +kernel
private theorem d32c1 : valid ⟨2,false,6⟩ = true := by decide +kernel
private theorem d32c2 : valid ⟨2,true,0⟩ = true := by decide +kernel
private theorem d32c3 : valid ⟨2,true,6⟩ = true := by decide +kernel
private theorem d32c4 : valid ⟨2,true,7⟩ = true := by decide +kernel
private theorem d32c5 : valid ⟨2,true,8⟩ = true := by decide +kernel
private theorem d32c6 : valid ⟨2,true,9⟩ = true := by decide +kernel

theorem date32 : verified 2 = true := by
  simp only [verified,d32c0,d32c1,d32c2,d32c3,d32c4,d32c5,d32c6,Bool.and_self]

private theorem d33c0 : valid ⟨3,false,0⟩ = true := by decide +kernel
private theorem d33c1 : valid ⟨3,false,6⟩ = true := by decide +kernel
private theorem d33c2 : valid ⟨3,true,0⟩ = true := by decide +kernel
private theorem d33c3 : valid ⟨3,true,6⟩ = true := by decide +kernel
private theorem d33c4 : valid ⟨3,true,7⟩ = true := by decide +kernel
private theorem d33c5 : valid ⟨3,true,8⟩ = true := by decide +kernel
private theorem d33c6 : valid ⟨3,true,9⟩ = true := by decide +kernel

theorem date33 : verified 3 = true := by
  simp only [verified,d33c0,d33c1,d33c2,d33c3,d33c4,d33c5,d33c6,Bool.and_self]

private theorem d34c0 : valid ⟨4,false,0⟩ = true := by decide +kernel
private theorem d34c1 : valid ⟨4,false,6⟩ = true := by decide +kernel
private theorem d34c2 : valid ⟨4,true,0⟩ = true := by decide +kernel
private theorem d34c3 : valid ⟨4,true,6⟩ = true := by decide +kernel
private theorem d34c4 : valid ⟨4,true,7⟩ = true := by decide +kernel
private theorem d34c5 : valid ⟨4,true,8⟩ = true := by decide +kernel
private theorem d34c6 : valid ⟨4,true,9⟩ = true := by decide +kernel

theorem date34 : verified 4 = true := by
  simp only [verified,d34c0,d34c1,d34c2,d34c3,d34c4,d34c5,d34c6,Bool.and_self]

private theorem d35c0 : valid ⟨5,false,0⟩ = true := by decide +kernel
private theorem d35c1 : valid ⟨5,false,6⟩ = true := by decide +kernel
private theorem d35c2 : valid ⟨5,true,0⟩ = true := by decide +kernel
private theorem d35c3 : valid ⟨5,true,6⟩ = true := by decide +kernel
private theorem d35c4 : valid ⟨5,true,7⟩ = true := by decide +kernel
private theorem d35c5 : valid ⟨5,true,8⟩ = true := by decide +kernel
private theorem d35c6 : valid ⟨5,true,9⟩ = true := by decide +kernel

theorem date35 : verified 5 = true := by
  simp only [verified,d35c0,d35c1,d35c2,d35c3,d35c4,d35c5,d35c6,Bool.and_self]

private theorem d36c0 : valid ⟨6,false,0⟩ = true := by decide +kernel
private theorem d36c1 : valid ⟨6,false,6⟩ = true := by decide +kernel
private theorem d36c2 : valid ⟨6,true,0⟩ = true := by decide +kernel
private theorem d36c3 : valid ⟨6,true,6⟩ = true := by decide +kernel
private theorem d36c4 : valid ⟨6,true,7⟩ = true := by decide +kernel
private theorem d36c5 : valid ⟨6,true,8⟩ = true := by decide +kernel
private theorem d36c6 : valid ⟨6,true,9⟩ = true := by decide +kernel

theorem date36 : verified 6 = true := by
  simp only [verified,d36c0,d36c1,d36c2,d36c3,d36c4,d36c5,d36c6,Bool.and_self]

private theorem d37c0 : valid ⟨7,false,0⟩ = true := by decide +kernel
private theorem d37c1 : valid ⟨7,false,6⟩ = true := by decide +kernel
private theorem d37c2 : valid ⟨7,true,0⟩ = true := by decide +kernel
private theorem d37c3 : valid ⟨7,true,6⟩ = true := by decide +kernel
private theorem d37c4 : valid ⟨7,true,7⟩ = true := by decide +kernel
private theorem d37c5 : valid ⟨7,true,8⟩ = true := by decide +kernel
private theorem d37c6 : valid ⟨7,true,9⟩ = true := by decide +kernel

theorem date37 : verified 7 = true := by
  simp only [verified,d37c0,d37c1,d37c2,d37c3,d37c4,d37c5,d37c6,Bool.and_self]

private theorem d38c0 : valid ⟨8,false,0⟩ = true := by decide +kernel
private theorem d38c1 : valid ⟨8,false,6⟩ = true := by decide +kernel
private theorem d38c2 : valid ⟨8,true,0⟩ = true := by decide +kernel
private theorem d38c3 : valid ⟨8,true,6⟩ = true := by decide +kernel
private theorem d38c4 : valid ⟨8,true,7⟩ = true := by decide +kernel
private theorem d38c5 : valid ⟨8,true,8⟩ = true := by decide +kernel
private theorem d38c6 : valid ⟨8,true,9⟩ = true := by decide +kernel

theorem date38 : verified 8 = true := by
  simp only [verified,d38c0,d38c1,d38c2,d38c3,d38c4,d38c5,d38c6,Bool.and_self]

private theorem d39c0 : valid ⟨9,false,0⟩ = true := by decide +kernel
private theorem d39c1 : valid ⟨9,false,6⟩ = true := by decide +kernel
private theorem d39c2 : valid ⟨9,true,0⟩ = true := by decide +kernel
private theorem d39c3 : valid ⟨9,true,6⟩ = true := by decide +kernel
private theorem d39c4 : valid ⟨9,true,7⟩ = true := by decide +kernel
private theorem d39c5 : valid ⟨9,true,8⟩ = true := by decide +kernel
private theorem d39c6 : valid ⟨9,true,9⟩ = true := by decide +kernel

theorem date39 : verified 9 = true := by
  simp only [verified,d39c0,d39c1,d39c2,d39c3,d39c4,d39c5,d39c6,Bool.and_self]

private theorem d40c0 : valid ⟨10,false,0⟩ = true := by decide +kernel
private theorem d40c1 : valid ⟨10,false,6⟩ = true := by decide +kernel
private theorem d40c2 : valid ⟨10,true,0⟩ = true := by decide +kernel
private theorem d40c3 : valid ⟨10,true,6⟩ = true := by decide +kernel
private theorem d40c4 : valid ⟨10,true,7⟩ = true := by decide +kernel
private theorem d40c5 : valid ⟨10,true,8⟩ = true := by decide +kernel
private theorem d40c6 : valid ⟨10,true,9⟩ = true := by decide +kernel

theorem date40 : verified 10 = true := by
  simp only [verified,d40c0,d40c1,d40c2,d40c3,d40c4,d40c5,d40c6,Bool.and_self]

private theorem d41c0 : valid ⟨11,false,0⟩ = true := by decide +kernel
private theorem d41c1 : valid ⟨11,false,6⟩ = true := by decide +kernel
private theorem d41c2 : valid ⟨11,true,0⟩ = true := by decide +kernel
private theorem d41c3 : valid ⟨11,true,6⟩ = true := by decide +kernel
private theorem d41c4 : valid ⟨11,true,7⟩ = true := by decide +kernel
private theorem d41c5 : valid ⟨11,true,8⟩ = true := by decide +kernel
private theorem d41c6 : valid ⟨11,true,9⟩ = true := by decide +kernel

theorem date41 : verified 11 = true := by
  simp only [verified,d41c0,d41c1,d41c2,d41c3,d41c4,d41c5,d41c6,Bool.and_self]

private theorem d42c0 : valid ⟨12,false,0⟩ = true := by decide +kernel
private theorem d42c1 : valid ⟨12,false,6⟩ = true := by decide +kernel
private theorem d42c2 : valid ⟨12,true,0⟩ = true := by decide +kernel
private theorem d42c3 : valid ⟨12,true,6⟩ = true := by decide +kernel
private theorem d42c4 : valid ⟨12,true,7⟩ = true := by decide +kernel
private theorem d42c5 : valid ⟨12,true,8⟩ = true := by decide +kernel
private theorem d42c6 : valid ⟨12,true,9⟩ = true := by decide +kernel

theorem date42 : verified 12 = true := by
  simp only [verified,d42c0,d42c1,d42c2,d42c3,d42c4,d42c5,d42c6,Bool.and_self]

private theorem d43c0 : valid ⟨13,false,0⟩ = true := by decide +kernel
private theorem d43c1 : valid ⟨13,false,6⟩ = true := by decide +kernel
private theorem d43c2 : valid ⟨13,true,0⟩ = true := by decide +kernel
private theorem d43c3 : valid ⟨13,true,6⟩ = true := by decide +kernel
private theorem d43c4 : valid ⟨13,true,7⟩ = true := by decide +kernel
private theorem d43c5 : valid ⟨13,true,8⟩ = true := by decide +kernel
private theorem d43c6 : valid ⟨13,true,9⟩ = true := by decide +kernel

theorem date43 : verified 13 = true := by
  simp only [verified,d43c0,d43c1,d43c2,d43c3,d43c4,d43c5,d43c6,Bool.and_self]

private theorem d44c0 : valid ⟨14,false,0⟩ = true := by decide +kernel
private theorem d44c1 : valid ⟨14,false,6⟩ = true := by decide +kernel
private theorem d44c2 : valid ⟨14,true,0⟩ = true := by decide +kernel
private theorem d44c3 : valid ⟨14,true,6⟩ = true := by decide +kernel
private theorem d44c4 : valid ⟨14,true,7⟩ = true := by decide +kernel
private theorem d44c5 : valid ⟨14,true,8⟩ = true := by decide +kernel
private theorem d44c6 : valid ⟨14,true,9⟩ = true := by decide +kernel

theorem date44 : verified 14 = true := by
  simp only [verified,d44c0,d44c1,d44c2,d44c3,d44c4,d44c5,d44c6,Bool.and_self]

theorem verified_all (i : Fin 15) : verified i = true := by
  fin_cases i
  · exact date30
  · exact date31
  · exact date32
  · exact date33
  · exact date34
  · exact date35
  · exact date36
  · exact date37
  · exact date38
  · exact date39
  · exact date40
  · exact date41
  · exact date42
  · exact date43
  · exact date44

#print axioms verified_all
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.ForestMoment.Input
