import Uniform2754RimArithmeticScaleAdaptiveBuild
import Uniform2754RimArithmeticScaleJobInterface2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive.Support513
open Pool
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 4096

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def claims : List Claim := eval% buildClaims (sorted jobs13)

set_option maxHeartbeats 800000000 in
set_option maxRecDepth 1000000 in
private def rTree : RTree := eval% buildRTree claims
private def g := rTree.get 9

def right91 := g 0
def right95 := g 1
def right121 := g 2
def right122 := g 3
def right123 := g 4
def right125 := g 5
def right126 := g 6
def right127 := g 7
def right139 := g 8
def right143 := g 9
def right147 := g 10
def right151 := g 11
def right169 := g 12
def right170 := g 13
def right171 := g 14
def right173 := g 15
def right174 := g 16
def right175 := g 17
def right177 := g 18
def right178 := g 19
def right179 := g 20
def right181 := g 21
def right182 := g 22
def right183 := g 23
def right219 := g 24
def right223 := g 25
def right249 := g 26
def right250 := g 27
def right251 := g 28
def right253 := g 29
def right254 := g 30
def right255 := g 31
def right331 := g 32
def right335 := g 33
def right337 := g 34
def right338 := g 35
def right339 := g 36
def right341 := g 37
def right342 := g 38
def right343 := g 39
def right347 := g 40
def right351 := g 41
def right361 := g 42
def right362 := g 43
def right363 := g 44
def right365 := g 45
def right366 := g 46
def right367 := g 47
def right368 := g 48
def right369 := g 49
def right370 := g 50
def right371 := g 51
def right372 := g 52
def right373 := g 53
def right374 := g 54
def right375 := g 55
def right377 := g 56
def right378 := g 57
def right379 := g 58
def right381 := g 59
def right382 := g 60
def right383 := g 61
def right385 := g 62
def right386 := g 63
def right387 := g 64
def right389 := g 65
def right390 := g 66
def right391 := g 67
def right395 := g 68
def right399 := g 69
def right403 := g 70
def right407 := g 71
def right416 := g 72
def right417 := g 73
def right418 := g 74
def right419 := g 75
def right420 := g 76
def right421 := g 77
def right422 := g 78
def right423 := g 79
def right425 := g 80
def right426 := g 81
def right427 := g 82
def right429 := g 83
def right430 := g 84
def right431 := g 85
def right433 := g 86
def right434 := g 87
def right435 := g 88
def right437 := g 89
def right438 := g 90
def right439 := g 91
def right459 := g 92
def right463 := g 93
def right465 := g 94
def right466 := g 95
def right467 := g 96
def right469 := g 97
def right470 := g 98
def right471 := g 99
def right475 := g 100
def right479 := g 101
def right489 := g 102
def right490 := g 103
def right491 := g 104
def right493 := g 105
def right494 := g 106
def right495 := g 107
def right496 := g 108
def right497 := g 109
def right498 := g 110
def right499 := g 111
def right500 := g 112
def right501 := g 113
def right502 := g 114
def right503 := g 115
def right505 := g 116
def right506 := g 117
def right507 := g 118
def right509 := g 119
def right510 := g 120
def right511 := g 121
def right2059 := g 122
def right2063 := g 123
def right2065 := g 124
def right2066 := g 125
def right2067 := g 126
def right2069 := g 127
def right2070 := g 128
def right2071 := g 129
def right2075 := g 130
def right2079 := g 131
def right2089 := g 132
def right2090 := g 133
def right2091 := g 134
def right2093 := g 135
def right2094 := g 136
def right2095 := g 137
def right2096 := g 138
def right2097 := g 139
def right2098 := g 140
def right2099 := g 141
def right2100 := g 142
def right2101 := g 143
def right2102 := g 144
def right2103 := g 145
def right2105 := g 146
def right2106 := g 147
def right2107 := g 148
def right2109 := g 149
def right2110 := g 150
def right2111 := g 151
def right2139 := g 152
def right2143 := g 153
def right2169 := g 154
def right2170 := g 155
def right2171 := g 156
def right2173 := g 157
def right2174 := g 158
def right2175 := g 159
def right2187 := g 160
def right2191 := g 161
def right2193 := g 162
def right2194 := g 163
def right2195 := g 164
def right2197 := g 165
def right2198 := g 166
def right2199 := g 167
def right2203 := g 168
def right2207 := g 169
def right2217 := g 170
def right2218 := g 171
def right2219 := g 172
def right2221 := g 173
def right2222 := g 174
def right2223 := g 175
def right2224 := g 176
def right2225 := g 177
def right2226 := g 178
def right2227 := g 179
def right2228 := g 180
def right2229 := g 181
def right2230 := g 182
def right2231 := g 183
def right2233 := g 184
def right2234 := g 185
def right2235 := g 186
def right2237 := g 187
def right2238 := g 188
def right2239 := g 189
def right2267 := g 190
def right2271 := g 191
def right2297 := g 192
def right2298 := g 193
def right2299 := g 194
def right2301 := g 195
def right2302 := g 196
def right2303 := g 197
def right2305 := g 198
def right2306 := g 199
def right2307 := g 200
def right2309 := g 201
def right2310 := g 202
def right2311 := g 203
def right2315 := g 204
def right2319 := g 205
def right2321 := g 206
def right2322 := g 207
def right2323 := g 208
def right2325 := g 209
def right2326 := g 210
def right2327 := g 211
def right2331 := g 212
def right2335 := g 213
def right2336 := g 214
def right2337 := g 215
def right2338 := g 216
def right2339 := g 217
def right2340 := g 218
def right2341 := g 219
def right2342 := g 220
def right2343 := g 221
def right2345 := g 222
def right2346 := g 223
def right2347 := g 224
def right2349 := g 225
def right2350 := g 226
def right2351 := g 227
def right2352 := g 228
def right2353 := g 229
def right2354 := g 230
def right2355 := g 231
def right2356 := g 232
def right2357 := g 233
def right2358 := g 234
def right2359 := g 235
def right2361 := g 236
def right2362 := g 237
def right2363 := g 238
def right2365 := g 239
def right2366 := g 240
def right2367 := g 241
def right2379 := g 242
def right2383 := g 243
def right2385 := g 244
def right2386 := g 245
def right2387 := g 246
def right2389 := g 247
def right2390 := g 248
def right2391 := g 249
def right2395 := g 250
def right2399 := g 251
def right2409 := g 252
def right2410 := g 253
def right2411 := g 254
def right2413 := g 255
def right2414 := g 256
def right2415 := g 257
def right2416 := g 258
def right2417 := g 259
def right2418 := g 260
def right2419 := g 261
def right2420 := g 262
def right2421 := g 263
def right2422 := g 264
def right2423 := g 265
def right2425 := g 266
def right2426 := g 267
def right2427 := g 268
def right2429 := g 269
def right2430 := g 270
def right2431 := g 271
def right2433 := g 272
def right2434 := g 273
def right2435 := g 274
def right2437 := g 275
def right2438 := g 276
def right2439 := g 277
def right2443 := g 278
def right2447 := g 279
def right2449 := g 280
def right2450 := g 281
def right2451 := g 282
def right2453 := g 283
def right2454 := g 284
def right2455 := g 285
def right2459 := g 286
def right2463 := g 287
def right2464 := g 288
def right2465 := g 289
def right2466 := g 290
def right2467 := g 291
def right2468 := g 292
def right2469 := g 293
def right2470 := g 294
def right2471 := g 295
def right2473 := g 296
def right2474 := g 297
def right2475 := g 298
def right2477 := g 299
def right2478 := g 300
def right2479 := g 301
def right2480 := g 302
def right2481 := g 303
def right2482 := g 304
def right2483 := g 305
def right2484 := g 306
def right2485 := g 307
def right2486 := g 308
def right2487 := g 309
def right2489 := g 310
def right2490 := g 311
def right2491 := g 312
def right2493 := g 313
def right2494 := g 314
def right2495 := g 315
def right2507 := g 316
def right2511 := g 317
def right2513 := g 318
def right2514 := g 319
def right2515 := g 320
def right2517 := g 321
def right2518 := g 322
def right2519 := g 323
def right2523 := g 324
def right2527 := g 325
def right2537 := g 326
def right2538 := g 327
def right2539 := g 328
def right2541 := g 329
def right2542 := g 330
def right2543 := g 331
def right2544 := g 332
def right2545 := g 333
def right2546 := g 334
def right2547 := g 335
def right2548 := g 336
def right2549 := g 337
def right2550 := g 338
def right2551 := g 339
def right2553 := g 340
def right2554 := g 341
def right2555 := g 342
def right2557 := g 343
def right2558 := g 344
def right2559 := g 345

def routes := payload claims

private theorem order_ok : sorted jobs13 = lines claims := by
  apply eq_of_beq
  decide +kernel

private theorem ready_c0 : ((claims.drop 0).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c1 : ((claims.drop 32).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c2 : ((claims.drop 64).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c3 : ((claims.drop 96).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c4 : ((claims.drop 128).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c5 : ((claims.drop 160).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c6 : ((claims.drop 192).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c7 : ((claims.drop 224).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c8 : ((claims.drop 256).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c9 : ((claims.drop 288).take 32).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_c10 : ((claims.drop 320).take 26).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel
private theorem ready_end : (claims.drop 346).all (fun a => verifyRoute a.2.1 a.2.2) = true := by decide +kernel

private theorem ready_ok : ready claims = true :=
  ready_of_drop0 (ready_drop_step (by decide) ready_c0 (ready_drop_step (by decide) ready_c1 (ready_drop_step (by decide) ready_c2 (ready_drop_step (by decide) ready_c3 (ready_drop_step (by decide) ready_c4 (ready_drop_step (by decide) ready_c5 (ready_drop_step (by decide) ready_c6 (ready_drop_step (by decide) ready_c7 (ready_drop_step (by decide) ready_c8 (ready_drop_step (by decide) ready_c9 (ready_drop_step (by decide) ready_c10 ready_end)))))))))))

theorem routes_ok : Covers [5,4,3,2] (1, 3) routes := by
  apply covered bank5 bank3 (1, 3) _ ready_ok
  rw [jobs13_eq, order_ok]

#print axioms order_ok
#print axioms routes_ok
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Adaptive.Support513
