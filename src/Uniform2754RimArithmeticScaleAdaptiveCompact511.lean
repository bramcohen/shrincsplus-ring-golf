import Uniform2754RimArithmeticScaleAdaptiveBuild
import Uniform2754RimArithmeticScaleJobInterface2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive.Support511
open Pool
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def claims : List Claim := eval% buildClaims (sorted jobs11)

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def rTree : RTree := eval% buildRTree claims
private def g := rTree.get 9

def right219 := g 0
def right223 := g 1
def right249 := g 2
def right250 := g 3
def right251 := g 4
def right253 := g 5
def right254 := g 6
def right255 := g 7
def right459 := g 8
def right463 := g 9
def right465 := g 10
def right466 := g 11
def right467 := g 12
def right469 := g 13
def right470 := g 14
def right471 := g 15
def right475 := g 16
def right479 := g 17
def right489 := g 18
def right490 := g 19
def right491 := g 20
def right493 := g 21
def right494 := g 22
def right495 := g 23
def right496 := g 24
def right497 := g 25
def right498 := g 26
def right499 := g 27
def right500 := g 28
def right501 := g 29
def right502 := g 30
def right503 := g 31
def right505 := g 32
def right506 := g 33
def right507 := g 34
def right509 := g 35
def right510 := g 36
def right511 := g 37
def right2139 := g 38
def right2143 := g 39
def right2169 := g 40
def right2170 := g 41
def right2171 := g 42
def right2173 := g 43
def right2174 := g 44
def right2175 := g 45
def right2187 := g 46
def right2191 := g 47
def right2193 := g 48
def right2194 := g 49
def right2197 := g 50
def right2198 := g 51
def right2203 := g 52
def right2207 := g 53
def right2217 := g 54
def right2218 := g 55
def right2219 := g 56
def right2221 := g 57
def right2222 := g 58
def right2223 := g 59
def right2224 := g 60
def right2225 := g 61
def right2226 := g 62
def right2228 := g 63
def right2229 := g 64
def right2230 := g 65
def right2233 := g 66
def right2234 := g 67
def right2235 := g 68
def right2237 := g 69
def right2238 := g 70
def right2239 := g 71
def right2267 := g 72
def right2271 := g 73
def right2297 := g 74
def right2298 := g 75
def right2299 := g 76
def right2301 := g 77
def right2302 := g 78
def right2303 := g 79
def right2379 := g 80
def right2383 := g 81
def right2385 := g 82
def right2386 := g 83
def right2387 := g 84
def right2389 := g 85
def right2390 := g 86
def right2391 := g 87
def right2395 := g 88
def right2399 := g 89
def right2409 := g 90
def right2410 := g 91
def right2411 := g 92
def right2413 := g 93
def right2414 := g 94
def right2415 := g 95
def right2416 := g 96
def right2417 := g 97
def right2418 := g 98
def right2419 := g 99
def right2420 := g 100
def right2421 := g 101
def right2422 := g 102
def right2423 := g 103
def right2425 := g 104
def right2426 := g 105
def right2427 := g 106
def right2429 := g 107
def right2430 := g 108
def right2431 := g 109
def right2433 := g 110
def right2434 := g 111
def right2435 := g 112
def right2437 := g 113
def right2438 := g 114
def right2439 := g 115
def right2443 := g 116
def right2447 := g 117
def right2449 := g 118
def right2450 := g 119
def right2451 := g 120
def right2453 := g 121
def right2454 := g 122
def right2455 := g 123
def right2459 := g 124
def right2463 := g 125
def right2464 := g 126
def right2465 := g 127
def right2466 := g 128
def right2467 := g 129
def right2468 := g 130
def right2469 := g 131
def right2470 := g 132
def right2471 := g 133
def right2473 := g 134
def right2474 := g 135
def right2475 := g 136
def right2477 := g 137
def right2478 := g 138
def right2479 := g 139
def right2480 := g 140
def right2481 := g 141
def right2482 := g 142
def right2483 := g 143
def right2484 := g 144
def right2485 := g 145
def right2486 := g 146
def right2487 := g 147
def right2489 := g 148
def right2490 := g 149
def right2491 := g 150
def right2493 := g 151
def right2494 := g 152
def right2495 := g 153
def right2507 := g 154
def right2511 := g 155
def right2513 := g 156
def right2514 := g 157
def right2515 := g 158
def right2517 := g 159
def right2518 := g 160
def right2519 := g 161
def right2523 := g 162
def right2527 := g 163
def right2537 := g 164
def right2538 := g 165
def right2539 := g 166
def right2541 := g 167
def right2542 := g 168
def right2543 := g 169
def right2544 := g 170
def right2545 := g 171
def right2546 := g 172
def right2547 := g 173
def right2548 := g 174
def right2549 := g 175
def right2550 := g 176
def right2551 := g 177
def right2553 := g 178
def right2554 := g 179
def right2555 := g 180
def right2557 := g 181
def right2558 := g 182
def right2559 := g 183

def routes := payload claims

private theorem order_ok : sorted jobs11 = lines claims := by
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

theorem routes_ok : Covers [5,4,3,2] (1, 1) routes := by
  apply covered bank5 bank3 (1, 1) _ ready_ok
  rw [jobs11_eq, order_ok]

#print axioms order_ok
#print axioms routes_ok
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive.Support511
