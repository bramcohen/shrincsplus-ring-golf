import Uniform2754RimArithmeticScaleAdaptiveBuild
import Uniform2754RimArithmeticScaleJobInterface2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive.Support500
open Pool
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def claims : List Claim := eval% buildClaims (sorted literalJobs)

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def rTree : RTree := eval% buildRTree claims
private def g := rTree.get 9

def right1755 := g 0
def right1759 := g 1
def right1785 := g 2
def right1786 := g 3
def right1787 := g 4
def right1789 := g 5
def right1790 := g 6
def right1791 := g 7
def right1995 := g 8
def right1999 := g 9
def right2001 := g 10
def right2002 := g 11
def right2003 := g 12
def right2005 := g 13
def right2006 := g 14
def right2007 := g 15
def right2011 := g 16
def right2015 := g 17
def right2025 := g 18
def right2026 := g 19
def right2027 := g 20
def right2029 := g 21
def right2030 := g 22
def right2031 := g 23
def right2032 := g 24
def right2033 := g 25
def right2034 := g 26
def right2035 := g 27
def right2036 := g 28
def right2037 := g 29
def right2038 := g 30
def right2039 := g 31
def right2041 := g 32
def right2042 := g 33
def right2043 := g 34
def right2045 := g 35
def right2046 := g 36
def right2047 := g 37
def right3675 := g 38
def right3679 := g 39
def right3705 := g 40
def right3706 := g 41
def right3707 := g 42
def right3709 := g 43
def right3710 := g 44
def right3711 := g 45
def right3723 := g 46
def right3727 := g 47
def right3729 := g 48
def right3730 := g 49
def right3733 := g 50
def right3734 := g 51
def right3739 := g 52
def right3743 := g 53
def right3753 := g 54
def right3754 := g 55
def right3755 := g 56
def right3757 := g 57
def right3758 := g 58
def right3759 := g 59
def right3760 := g 60
def right3761 := g 61
def right3762 := g 62
def right3764 := g 63
def right3765 := g 64
def right3766 := g 65
def right3769 := g 66
def right3770 := g 67
def right3771 := g 68
def right3773 := g 69
def right3774 := g 70
def right3775 := g 71
def right3803 := g 72
def right3807 := g 73
def right3833 := g 74
def right3834 := g 75
def right3835 := g 76
def right3837 := g 77
def right3838 := g 78
def right3839 := g 79
def right3915 := g 80
def right3919 := g 81
def right3921 := g 82
def right3922 := g 83
def right3923 := g 84
def right3925 := g 85
def right3926 := g 86
def right3927 := g 87
def right3931 := g 88
def right3935 := g 89
def right3945 := g 90
def right3946 := g 91
def right3947 := g 92
def right3949 := g 93
def right3950 := g 94
def right3951 := g 95
def right3952 := g 96
def right3953 := g 97
def right3954 := g 98
def right3955 := g 99
def right3956 := g 100
def right3957 := g 101
def right3958 := g 102
def right3959 := g 103
def right3961 := g 104
def right3962 := g 105
def right3963 := g 106
def right3965 := g 107
def right3966 := g 108
def right3967 := g 109
def right3969 := g 110
def right3970 := g 111
def right3971 := g 112
def right3973 := g 113
def right3974 := g 114
def right3975 := g 115
def right3979 := g 116
def right3983 := g 117
def right3985 := g 118
def right3986 := g 119
def right3987 := g 120
def right3989 := g 121
def right3990 := g 122
def right3991 := g 123
def right3995 := g 124
def right3999 := g 125
def right4000 := g 126
def right4001 := g 127
def right4002 := g 128
def right4003 := g 129
def right4004 := g 130
def right4005 := g 131
def right4006 := g 132
def right4007 := g 133
def right4009 := g 134
def right4010 := g 135
def right4011 := g 136
def right4013 := g 137
def right4014 := g 138
def right4015 := g 139
def right4016 := g 140
def right4017 := g 141
def right4018 := g 142
def right4019 := g 143
def right4020 := g 144
def right4021 := g 145
def right4022 := g 146
def right4023 := g 147
def right4025 := g 148
def right4026 := g 149
def right4027 := g 150
def right4029 := g 151
def right4030 := g 152
def right4031 := g 153
def right4043 := g 154
def right4047 := g 155
def right4049 := g 156
def right4050 := g 157
def right4051 := g 158
def right4053 := g 159
def right4054 := g 160
def right4055 := g 161
def right4059 := g 162
def right4063 := g 163
def right4073 := g 164
def right4074 := g 165
def right4075 := g 166
def right4077 := g 167
def right4078 := g 168
def right4079 := g 169
def right4080 := g 170
def right4081 := g 171
def right4082 := g 172
def right4083 := g 173
def right4084 := g 174
def right4085 := g 175
def right4086 := g 176
def right4087 := g 177
def right4089 := g 178
def right4090 := g 179
def right4091 := g 180
def right4093 := g 181
def right4094 := g 182
def right4095 := g 183

def routes := payload claims

private theorem order_ok : sorted literalJobs = lines claims := by
  apply eq_of_beq
  decide +kernel

private theorem ready_c0 : ((claims.drop 0).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c1 : ((claims.drop 32).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c2 : ((claims.drop 64).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c3 : ((claims.drop 96).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c4 : ((claims.drop 128).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c5 : ((claims.drop 160).take 24).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_end : (claims.drop 184).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel

private theorem ready_ok : ready claims = true :=
  ready_of_drop0 (ready_drop_step (by decide) ready_c0 (ready_drop_step (by decide) ready_c1 (ready_drop_step (by decide) ready_c2 (ready_drop_step (by decide) ready_c3 (ready_drop_step (by decide) ready_c4 (ready_drop_step (by decide) ready_c5 ready_end))))))

theorem routes_ok : Covers [5,4,3,2] (0, 0) routes := by
  apply covered bank5 bank3 (0, 0) _ ready_ok
  rw [literalJobs_eq, order_ok]

#print axioms order_ok
#print axioms routes_ok
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive.Support500
