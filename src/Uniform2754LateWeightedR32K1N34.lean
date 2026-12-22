import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K1N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,34,32⟩
def factors := Factors.ofNum 5056 8982 5674

private def p32 : Recipe := ⟨0,65537,0xd1609e00b05b7d000d11a18008d15fda00d3609e00b05b7d000d31a18008d15fda00d5609e00b05b7d000d51a18008d15fda00d7609e00b05b7d000d71a18008d15fda00d9609e00b05b7d000d91a18008d15fda00db609e00b05b7d000d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨373,65538,0xd79d042d060b92400d79e439b178572500d79f1565f60308500d7d3123dd248acb00d7dd0b307a064e000d7e2b9d300bf16d00d726c6c71947c9200d77738e86da0d4e00d7a2e265351c29200db0d96aea598dfe00d7043646199dc4e00db5b4d3f6a75b6b00d74e0f87d99662b00dbb5ac6fc0b8fe100d79fa45417592f400dd090bc9f1157da00d7e654e223a8e5900dd224ba08d4b01e00d7bd9b1c54b87ff00dba33f6744e2eb100cfdf836e6c881d700d79dad5fee57ed500d79eeccdffd1cd500d79fbe98de4f63500d7d3e4be74737ac00d7ddddb11c311c000d7e38c53a2e9e4e00d727ba12d455ca300d7782c3428aed5f00d7a3d5b0f02a2a300d942fc35f20539900d70498cfed7e64400d9a068a07951adf00d74e9233b152cca00db069d7d0400a2100d7a04d86ffa58a500db3e46b3063fe9600d7e72762c5d3b3a00db5a9c086172c3a00d7be8e680fc681100d9cf775d248e4d300cfee75a295b1e3c⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨513,65538,0xd799be6c7d7bd6f00d79c4026953f2d20000000000000000000d73d6a1fd3aac4700d748706092f7b090000000000000000000d33409b25dd875c00d3da6f3693ddfbc00dbdb5d02db4f77b00d7aeb2e3db67b7100dbea017ddb84ed700d7b78e0933cd10900dbde98ccd779d2c00d79df6b13f62d1100dba813f609dc54000d74f86ab109930200db20bcc425784cc00d529370cc36627a00d50e8cd5cd29cdc00cbdef2d03d7247b0000000000000000000d79b1dd24e84d3d00d79da086d023d1f0000000000000000000d73e74ba5372e8c00d7497f332483b740000000000000000000d33467765e5566700d3db17eb06f312c00db209c6a53cb70e00d7b010d5753f19100db2a1b2d7c4053900d7b8fd34cea4b1900db23cd91be3ba0800d79f57bc152bbe600db03604a1cd589100d750982b01b65e900d960fbc46e0359f00d529a255824464200d33acdff69cf59800cb7a86703ab5a67⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨295,71790,0xd5d32ba333e56f2000000000000000000000000000000000000d514e156e179703000000000000000000000000000000000000cfbc275f0e041a000db9ae77406a08c200d7631c49665605e00db6b9936b8bfff000d734694171ac22000db277e5fe32314000d5d6e565962dea900d9a17febf6895e000d520e963f04a3d300d7a38dadee8a3e800d158fb44d836aad00d1173d4f329cde600c753434829a2039000000000000000000000000000000000000d5d4762f0096fec000000000000000000000000000000000000d5148ff861a7295000000000000000000000000000000000000cfaa720a084a6b000d9f7a88f063771e00d764a4434be6a3f00d9bf455f9c954ba00d7359cc6e27c92200d96cb4bc3e33cdd00d5d832e7c2954cc00d902eab4f4f1e8100d520a051388a6cf00d704e00fb4d05fc00d15053b7801e7df00cf4bca8832b8c5700c72c153251405cf⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨405,79233,0xd91b1796e0089c300d57f293804ad3e400d7c525188aebeed00d5290642bf919f000d745c26ec4578fc00d385c7c2ff36f1a00d58d7ec7509398900d187788bfd0a0ce00d34463286fc1a7400cd31d446cf4585b00cb15c98410c60cf00c1ec905f0796858⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨485,85062,0xcff65dd3437be5f00d1021463bd65df900d1069be786734ed00cd6544ca3b6ed2e00cd9ca00850d09e200cdbc2a9cf63f8f242c54c5325d89ba8f00c7f8cb8d57896a400c95b11b465cc01b00d78864ec8eb097a00d33e1c79bd1ff5a00d720eebe5db12db00d1c5d632c0a532a00d5764a440bb29c200d109b1dfc1f9cd000d38e137c71e2cc100cdd02e73d523eca00d108421c233061600c995024b716e36a00c76529cebbf3a1d00bf0a833f3b2242600cff6eca11dd8f7500d1025bcaaa9468300d106e34e73a1d7800cd65d832d5cec2900cd9d3370eb308da00cdbcbe05909f7eb42c5509c13b58855100c7fa28842d7e3e800c95bc02fd0c66be00d5e6a79cd672ae600d33e673d40ce61900d568586ea4ff03500d1c644486aa200400d3d509037a40ff800d109f946af2855a00d1f75ab1406bb8d00cdd0c1dc6f83dc300cf5464ae99ba19800c995b0c6dc68a0c00c5c34203e5f52de00bf0b9dac707501c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨588,89255,0xcd3ced4c665b6ea00cd455dcee86d1660000000000000000000c9beeb55cb581f300cb003e8981b46af0000000000000000000c1eba1765ac3f5000c5339dbbed8777f00d516d31565f399c00cfbb84a3426214d00d386f1c7882ad3400cf2c7f1f8549b0e00d1e0245c424793700cd4b3b50f0e961a00cfea1362e0f93df00cb161007776419100cd4bba37e892d2c00c5ce02d7c3e0e9200c39a424ab925f1600bb2c68959f7e74d0000000000000000000cd3d92cb260c7a100cd4604f45b043f30000000000000000000c9bfe762da7d0bd00cb00c278b78e5ee0000000000000000000c1edaddd786840200c534178f9d5071500d35afa398d5751000cfbc5cbeedcbc2c00d1e95d2d74ee90000cf2d13b8945d30c00d12dc9aa644d7f000cd4be3965edcdf700cf364d659d2579a00cb1697b691d85d800cba8dbd462da8f000c5ce9d8fa918a1900c306f6e599f145b00bb2aa8bb18ba48c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨625,91595,0xc986f2bf735e3ca000000000000000000000000000000000000c71d3553640f011000000000000000000000000000000000000bf8861a0a1a5ad400d167a35c4445a7900cd1b0978684907f00cfeb7eb115626ac00cb758ca4b630b6c00cf25aa43b11e9bc00c98f4b3d7df790f00cd23badf04f0ea500c7401d371df453f00c97c0caa27b9a0f00c1abc31b469d9c700bfc8351358d281400b715007fa4479fe000000000000000000000000000000000000c987f8ed7aaa3df000000000000000000000000000000000000c71dda9bcdfb5e7000000000000000000000000000000000000bf884be68aaa5cb00cfc05d8a4eaf2d500cd1bd293c454e9e00cf3431b9cd683a300cb7690da1f9e08c00cd71c3c3a5d01f400c99054aeeac502d00cb71e333cc4833700c740cd26dbfcf9800c7e705cd30bc69300c1abc67e4b53f9b00bf26031451d945e00b7129837dee8fd3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨680,93190,0xcd121c8c092390f00c958623979cb22a00cb71c0a26d8915c00c7bcb8f0ae562e900c9af949c311d41d00c5c9e8f105f8fb800c79c13edd322f0700c34f24bff8a86f800c3e7dc306b53bbb00bd2c9df8559a8f800bb17e8b1fd646b500b17e649aa6214ec⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨485,95153,0xc1c4737c762a62a00c1d4a79d5fec75000c1df4bfca82f10d00bdf1083830ea60e00bf27e84da93406100bf42e90fd008c2042b57f93126f3358300b902beef3c95e6100b95fcdd1b077ac700c9ffb5d6519929800c58c6ac577cf13100c94e3d4336f7f5600c3f09f0fc87625c00c7749bfc420423a00c1e68c155e708c300c54955655b2c50b00bf540ba67ebf4e800c148ca2fea7c37700b998c19f6b46dda00b76fe20f6df93f300adff3500b0e2a9900c1cbe9815f2d12900c1dc1da248ef24f00c1e6c2019131c0e00bdfd7a9b3c42a1300bf2e217f2ee026200bf49224155b4e2242b5bbc3833151d0300b90c51e21169f5600b96960c4854bbbd00cd3123c695187d300c591a314a26750700cb8e9f70397e98d00c3f75e00f6caee300c9bc6248497b8fb00c1ee021a47733c200c788c5a8714c49f00bf5a44d8046b6ea00c3881fa2455745000b9a25492401aed000b9b6bf4b06d852400af10f6d2630fac0⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨768,96852,0xbddfd08435dd0f600bdf0757babe7df40000000000000000000bb109de28aa0cb000bb44276cadf05d60000000000000000000b31a2d0c786980400b543ab08b20920100c71727a8fa4578400c1ad508a0eda3f300c5665fb01c8b2e800c1081ada3508ad000c3891954872016200bdfc11ebddb388a00c15cbdf42b53dbe00bb669833072b65600bd826e2e520c9fc00b5dd7078c10431100b3b0cf73be8fca300ab2ecde762f285d0000000000000000000bdf0eba7eb337f900bf00de655420fd10000000000000000000bb1f165162aaf1300bb531f95a80cc3c0000000000000000000b3748543bee221000b561872776b86cd00c94ced7cb6faf9e00c1b9657c70926b200c7ab67feb90abdd00c10ffbf37c2667400c5d4d2059f6774600bf06bba93649fd800c39feb4b43ec73400bb75e1691158a3b00bfccde079e3aae400b5fd1a9e1f0068f00b7021734dd1a6e500ab720c734cc11fc⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨886,97487,0xbb053aa03b3b2e9000000000000000000000000000000000000b74787cbdc0605a000000000000000000000000000000000000afbcfb03df96fe900c32861a0b993bb500bdc68b0f2e61bed00c17aa3f06c9fd1300bd1691188a68c6900bf9f1c3c07274f700bb0c508d202f3e300bd7422cbfe4440000b77a668536a402e00b9abf7160391b1500b1c7166642418f200afe4a658ced06f900a721cc55f3a14a7000000000000000000000000000000000000bb14a03b22d21ef000000000000000000000000000000000000b762d8612e06be4000000000000000000000000000000000000b12617eb3cebd9400c56178eeff5300400bddb9a034be6aa200c3c393a4ac8c59f00bd24792d835308800c1ef125c574812100bb1be16cf86705600bfbbd1bfe9aec5e00b796cf430ac4a8400bbfe671e7121b1e00b302f6f583bcb7900b32100d1e5137b000a77d69adde66ba5⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1081,97636,0xc17513be1b36ff600bb00566497782a900bfdbcf319e6b3a600b93b7d61b9a054c00bf03dad9b1756d400b731a531d98a03600bbcb72f0019798800b3a656ebefdf29000b7f61620ddafdbc00adc6468fc38618000af12dc5f476ec6800a350bbfb49b19e6⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨643,114804,0xb501ef00464739e00b50c1ac33dae3cf00b512c8d6bb63d4e00afea657e53a054e00b122b24afb4994d00b13c9ee7e24dfde42a7764c5a33a12b800a9e06f7f46a2f1000ab470260d55316800bf1649b612c6f9a00b94f1d290ae64ad00bd2d9f389115ac600b75b5bfddb10f0700bb15822e055fa2c00b51755e6f79cbde00b79acf6149c486400b14d12432a59da700b36f90d9e76366100ab7c205d51cd2a700a98ac3415f0ff04009f969252ac234b7⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨306,112931,0xb10c6059658d82100b116389dfacb77a0000000000000000000ad1156eb049022f00ad4359114985e7a0000000000000000000a5015485cb0dcc200a724a9d235c7c2700bb10cd397279d6300b545d73200fa9b300b92cc586552d9b800b358364e6df08b800b71bc31798b791200b11d1943d032c5b00b3b7c494eaff30600ad64bfb7f34cb8500afb83cdb45fc7f200a7b3df1518e63fa00a5af8b90970f76e009bc57eacb5be040⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨332,111609,0xad2533cfe9b6a3d000000000000000000000000000000000000a949ba59ba76eb8000000000000000000000000000000000000a185ceb0740c7bf00b7160ac84e3842d00b14b5a8524627c000b536ba962d40ea700af639706e7e3aad00b32afd0e183c15700ad2d57665a3026d00afdad67d4d363d600a97b897d675983e00abe9060442d9e5300a3943192af11fa000a1d8acba9937a950097a390e44ba9285⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨364,111030,0xb325b7bdc63964f00ad5c0a424615c5900b149ac8b84f72e700ab7703c52f866e900af3d9c776f89a6d00a93cdb52e3e33db00abf0b6c764314a100a578acbbcdfb69500a7de786105b19f6009f2425a44c8c1a3009dbd64a8e837b7d00933cc701da145c7⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨331,111890,0xa529a01c0de3cae00a534d6760cad81600a53c33a03cb24a400a11545885b235bd00a14a8927a2b004d00a168e28bdb9d06442976a20a1e308df70099f197163fb1a99009b533b34e82639c00af39dfbfbcfcebb00a96f7fb3c51ca9700ad5c3ae5c5592d200a7861b4744b1faa00ab47e0ab40d0e2e00a54137f9e0125f300a7e9a371829158500a17c24b93b7918800a3a29b60697fa23009b8a94379cbe65700998ac486c806581008f96658e8a3ab81⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨281,112955,0xa135cb37168bc4500a140f428b7e279700000000000000000009d2ddb231e1b1b1009d679dbed4236fd0000000000000000000950bd6ba3d955e300973295fc418a88700ab485e8e2f57d0f00a57be7814706bb500a9694debcf0221500a3903ff0fab3c4d00a753062e23a8b5c00a148bea587caed000a501c9915593daf009d8e3885e2351bb009feba20d88c3d640097c785e4c5e777c0095d36a4e54d4c2a008bd6ffc74154f8b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨303,113227,0x9d4e99a1d4b167300000000000000000000000000000000000099684a4469ae5db000000000000000000000000000000000000919d37270414f7600a7571d1185114ad00a189e624a05235000a57956e58ffdb90009f9f7a2ee9a2ebf00a363d8df4f48c71009d57ea02432c6fb00a11293240e51ca50099a11d88333b614009d0f78e649156690093aaab15859ca0f00930424e043cd4c40087bc0a6a2651fe0⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨331,113374,0xa36a9ed43949b4f009d9d110ab777a7e00a18e2b646ed3466009bb2f9eb53b4435009f762e5ec0fbbb70099659f24ca7a2cf009d1c4c4a59b174300959adcf159d8ae4009909c1a2360ff1e008f38a333e52c64b008df01cfef8dad6d008354a3879639794⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨291,114422,0x954d9345042b9d400955a3ae756b7b940095628a9a483415600912fdd89fe4b8e5009169f6c72a3d23e00918b1158bccb74842878fd83983841ee008b0d68b9ec74084008b6e3030a42acc5009f8062a54298c1c0099b0bb5e42861b7009da0d7269c179ea0097c0b8bc4200d97009b7f0efa83ef276009568343092dc2be009916f7e82f3f8d00091a013010698a810093d34e23a6152db008ba96afae1f99080089bef3dd0e7dd48007fc1bff7b7975fa⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨243,115381,0x915af749ee6e7d100916781eea50b73e00000000000000000008d4c7825801e48e008d8b9623a6aac770000000000000000000852bd3fd25ad78f00874f7033f0164d0009b8ec39405f3cf80095bc3843fd7a2230099ad8ccb061712f0093ca1ae1798f94f00978a84105068f780091704393cfff18d009525e9d913ddad6008db5c481526ce06009113a99762ace460087ef6b00f024e1d00870c3d659a0bbe9007d073244a1c6521⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨268,115446,0x8d778e02468efe1000000000000000000000000000000000000898eea8e2996e0c00000000000000000000000000000000000081d10edb6b4369d00979e7a0d5f1e5170091caef159df88870095bf2d3e87bb8eb008fdaeda7e3b110c00939de234632cb54008d8200d09a6f2ab009139e376849053e0089cd25192033458008d323963a5a3bbb0083d61ca1b1b1dbc00832c32f21f171bb0077f591fc45aafb3⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115398,0x93b5235d4f2d21a008de1044b1838c610091d7bdd5c46b07b008bf1ee31e327a08008fb40dd3007874e008992fdc002120d0008d467e446b7eea70085c9c4c3083369100892e5cd2fb7fb4d007f60e286462c1b0007f15662c9de7ff9007375c2066f8549a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116031,0x857ee389115429400858c8a815eb24cf008595a6df615db6f0081636ce77f5a4b30081a1dc1311b7df40081c527b0deaf5bb0077fa673bb23ede2007b49eb3af40292f007bafc8e63be00cf008fcb8e96b204a7e0089f889eb73f122f008debb059d4e0a2c00890228c1b0e63ac008bbf0afa075cc1f00859baf706ff9279008943303440619900081db5622f1ef9dc0085110fd6e57fdd3007bf0648a85bf6d90079ee415a1d612a8007106135c8b5183a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116348,0x8187f6fa30542a2008195d04fd75130700000000000000000007d79146f5ec8e09007dbebb1a52afc1a0000000000000000000750b5fb9deb1d7d0077714ecb6a9b197008bcf8d2b8880e520085fb84a21404efb0089eec79348f925a00850363b89dcf3a80087c35fe801af80a00819f595de29c67d00854e8cd9b1fd073007dec80553c4ed58008139005bdaa0cd6007911b863a5df8b6007573a02c79615290067019ca5e614cbb⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116053,0x7d95d7e7071e76500000000000000000000000000000000000079a3f9fb4058a030000000000000000000000000000000000007116267c2979e6b0087cc35eb2abcb1f0081f7c63055c687d0085ecedae6602eac008102bd72186c0ff0083c4dbbf3872914007da1374a9b68385008153997fc9616980079e8d9a2772fa5a007d40edafe9ee5a10073b51e86ee1c0bf006bb0935524270be005dbf09bea111cf9⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116009,0x83ca8ea13f0bb6c007df606dcd74c65c0081ea7532cbf4ef6007d011eea1fe8bc0007fbef763b5a0262007997f4713396ec3007d44e6011a5916d0075b34537585303a0079119975da044f7006d444a953b8f3760061d299a85acef1b00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117438,0x754982c098b977700755c5f6ddc8e7470075670d710e46a5d006fccf9d51097d5f007130a3a4a9ef8b30071552532179e828006390b53a28255270067ea016e68f317e00694f66fcd5ebf2c007fc0a0a19320c640079e8933849b5769007dd70480782b7070077e864bf32e6160007b9bf6ed99a9e8e00756e54579e87e9a00791247a832cde8300716c3543f72a79d00735da9cebd2f723006984d88ce9953340000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119697,0x712245c881f1dc7007132083e434512600000000000000000006b81b35ba25af39006d05eb62cc029f500000000000000000005f2dd4878077aa40063f94748f673b3c007b9fb3e7f5c97e40075c0fdb44f8c48d0079ab50252e9b3340073b633f39ebc98100776bc5f63cb079100713c78a5e638c280073dbe2f5800d7ca006d3074db936c195006f4c865bdd51be2006590f73b03cbc290000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121398,0x6d01f115427f8d30000000000000000000000000000000000006779454522aadec0000000000000000000000000000000000005b373ce4b9d53cc00777125bfb56e1cf00718c400345653ed007576078ea648a17006f7ccf67c2636f90073396dc0bae5032006d0d5db1ad6b560006f96ee05fc406290067f1b59aaad793d006b2da692784005000612e063eee7f5b30000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122644,0x733e8fc3aacf0fb006d5469e60202d5100713f1b2814e88df006b42e6261588a20006f06e15847ae7990067bcdd9babb409c006b4ae9c8ced0ab300636a5be833038290065cf47147d3ac9100577413e59eb8d5f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 261495842503267019071850166323830351069118258277943293888100

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K1N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
