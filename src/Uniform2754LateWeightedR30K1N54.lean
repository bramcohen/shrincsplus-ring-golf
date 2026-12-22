import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,54,30⟩
def factors := Factors.ofNum 4297 5341 4484

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34f7c238a8bdf900d34f7c238a8bdf90000000000000000000d54f7c238a8bdf900d54f7c238a8bdf90000000000000000000d74f7c238a8bdf900d74f7c238a8bdf900cfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨65,65538,0xd5ccfe6d9cbb714000000000000000000000000000000000000d72c10da1b3ce50000000000000000000000000000000000000d75ccd573b0fba300d90c2a9a7843c1800d5049b83579a6f200d965ed0fc5b729b00d55bf9cdc265d0600d9dd25ebc9bb86500d5cd802379f194600db3d0f22db33f4000d72db3b1b0dab9100db9cef25a0cad2700d768ed5867294a600dbb3f99f2f33f9600d196fea62338406000000000000000000000000000000000000d72894bec48a3b4000000000000000000000000000000000000d781ddc2dd7c702000000000000000000000000000000000000d7bf79bc1e27e2700d57d7fc8a53ebaf00d54f85ae7eed56300d5fd261ed6d7fb800d5bfe598501138d00d753394e35278b200d728e9503ecbcf200d7c23580d0c3a2e00d783ffe99a444d400d92334c7358341000d7cf4937a578f7c00d91f36599ccb91500d1c2dbdb407f721⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨176,65538,0xd7a306d6f63812700d75a175a8bdc11800d7c750a43644d0700d775014cd89796300d7db1a5a315667e00d779dbfe4e82b6000d7caeb8c74fad3b00d7531d8575e28e900d761cf7d9f1d76c00d567a268429083300d3304d2751dc27b00cf28bc1fb66e61f⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69235,0xd5e24ba4d5ce49b00d5e8fb20377c9b900d5ed5f2da17755500d51de8f6e1701e800d535e2f338c7d7300d5438c4a64e955000cf2944be949cd5400d161c0460ef8d5500d1d11414fbf860500db836ce422fdfce00d752b0075a256b100db64922a854f5ef00d732cecd6d72ae800db306670190bc8700d5f05cfcd46298400d9cae077f411fba00d54c3793d61611d00d902925b577742b00d30a9b19d607c7700d31f7d5b760ad2800c9265815fe656da00d5dfc797e0b321700d5e67713426173400d5eadb20ac5c2d100d51c06a55173a5d00d53400a1a8cb5e800d541a9f8d4ecdc500cf20c598185acdd00d15d80b2d0d7d1800d1ccd481bdd75ca00d919afff04516ca00d75118321c032ae00d9040dbddd1dbc900d731566eeed91a200d7bd4efd20a18df00d5edd8efdf476fe00d7510b72165251000d54a5542461999200d57c94b7c625e4700d3087b5036f745900cf87347efa367df00c91618613822880⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨581,76631,0xd3ce6c44044350b00d3d5464fb52b8710000000000000000000d1db0790c521db500d300f8fd39077120000000000000000000cba6257626c6b8800cdc19e00579b6dc00d9edbb28968cccc00d5a05967596e3bc00d998429dc75b5c200d5510140f56d22300d93409f622e0ade00d3d9ffa98e7f44b00d79437eb7da8ec800d30dc25bbc5ee0800d57d69410883b9f00cf40f48bf59c43d00cd8c1a95c29b61c00c5554e1207595850000000000000000000d3c8e5769745a0700d3cfb80fe5f1fac0000000000000000000d1d36651d1174d500d1fa2a108ebbef90000000000000000000cb8853d2b3bfc7200cdb16630c23d48800d769780cf66c4e000d59c2d043a262a800d72c145b1738d8400d54d7476ca3fe6900d5c63668de3ffa700d3d46c56f0d143100d52b645e1dc1b5c00d309d222098e80400d31b76daa14febe00cf387221e7f121b00cb1c3037118434d00c51a4ccfbdd038c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨477,81935,0xd174d566a4f0ace000000000000000000000000000000000000cf5ccaf5802bcee000000000000000000000000000000000000c95a3b3387e702100d7e07a28fe8ada400d38b38f7dfaed6c00d772420a9150f6f00d328d41a3e31c9500d7007821ed9fc1400d179d6532682df400d52eb804da6dbbb00cf76d87f8cfc13c00d1e81ef0293582e00cb4795011f1d49500c9d1f491ca58c8e00c14611ad7f2fb3f000000000000000000000000000000000000d16caa5a4ba786a000000000000000000000000000000000000cf52337b22b44ad000000000000000000000000000000000000c9364671f3fcb4800d561632074d573c00d38477a55dfe4d300d51195220c65ad200d3234ff9a61c12a00d37c54c0416b19900d1719ea707e85d800d1c37d89d00fe6800cf6c01749ba0e5900cf6e2902cb1f77300cb3375e47157a4100c752e88494525aa00c10c5de961e1ff9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨467,86201,0xd320f000cb303f400d1334bfa24d259700d1a7f949ae6a15900cfb1a498c17d00400d112bc0a61688e500cdf73233f6fb3b900cf28b3f4e4e423400cbadba9416e69af00cb9b70851415b1f00c5e50856cb62a1e00c36bc1f4669d5ec00bb9c2fa72da4f39⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨325,90113,0xcb1d46514e9f06300cb262d8075ff61d00cb2c0667a04743e00c762b3646fe583900c79f7792608695800c7c2174546951fa6abf5fac28736397800c1b98baaa54439000c327d86d76c65f900d30cf562e2aec3600cdaa0f3442674b700d1746ad0aaa24a000cd1c51778c01bfc00cfbeb916c1ba20400cb30023c19e7faf00cdaf437741ecac200c7d80fdb25a6a2100c9eb00d58a4445900c355ca5e0468dab00c170df270ba68b600b92010d1db1197100cb1df8ce1c4fdca00cb26dffd43b038300cb2cb8e46df81a500c763f7eb234495e00c7a0bc1913e5a7d00c7c35bcbf9f431f6abf66dbbdca7678600c1bbdfbca46751e00c32902767657ebf00d15fe2649d6200600cdaaee443f5197100cfea4f81659d91c00cd1ce8eb9749a9700cf27aa14c404efd00cb30b4b8e798d1400cd208df1085f77d00c7d95461d905b4600c9515475c92558000c356f46703fa67300bff4557c55cb9e400b92302b4f54dfc3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨441,93095,0xc74dc638673bffe00c757c48636355270000000000000000000c3ab6a55bac7aa600c3f0633a26bea1d0000000000000000000bd1ea5e87e4f2fd00bf267a5f33c51ed00cf51a7d3fe3ed4300cb07e8732b8021700cdc487c805cbb5300c95469ba28f9a6400cd0682b3f57dc0600c75eb9a6620bb8000c9f3f622f61b50600c50f30e286709e400c7358b28106892a00bfa4cc61b0ed50800bded4a06920d0f300b56eb84f9b185220000000000000000000c74f413b8325bf800c75943a9f6a737c0000000000000000000c3ad8521c4dac1c00c3f2980aa663fed0000000000000000000bd1fb2f7f08133800bf27bdd31bc6b1600cdbac7e43b661d500cb0901ce1e73e1b00cd2a9f99e8a360600c955d6c7b485af800cb5c1b6d9113d9000c7603b9a04b0fc400c94e52f00b6317900c510538c04ce3cd00c5a42bba0afb90f00bfa6480443fdcc200bd50ac5b610abbd00b5699bf59d307aa⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨450,94449,0xc38c4b807d17922000000000000000000000000000000000000c113f647ef4fdc1000000000000000000000000000000000000b9dea4ff53b692100cb90737d34f9a0600c7371d65479c84b00cb08f53888e86a000c58c8d2915a216000c930a526edef89600c39585f7056ede600c7229a033a24f8100c13797e30896e8c00c36f9ec095d3de000bbb4e235983c10400bb2ba39a5c1cc8300b19cfd999978aa8000000000000000000000000000000000000c395b92e0e9d6bc000000000000000000000000000000000000c11c06859bc665b000000000000000000000000000000000000b9fd48278ad611f00cdcd4f8a744eb0800c73dd32cf71d6a100cd3139bd2876fc500c5952a9b1e8944f00cb5ef1c06088b8f00c39efb40fb877a500c94ec43b47b326400c13fbf2c2b97adc00c5a77d790a9919000bbc5224e140333000bd592d6f89ac87f00b19c1fe325b88ad⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1014,94979,0xcb0c092f6153ed900c377653c92096f100c960a64f855c1e100c1dc66176119a6c00c79237ce51e904c00bfe432388fd0b6f00c5792359fdd3a6100bd6813320e0c36300c1c5bab462dbfb500b7b11be868ccb8e00b96c6bac5099af600adc308cd8abba09⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨580,101173,0xbd2882aa4c82f8600bd3266c23728e4a00bd38e5c3e39350800b957568c421af0f00b98f5feeed36b8700b9af4dbcfb5d8966ab1a4d66ea8164cd00b3b3ca6fc30b61800b5203891aa03ab600c5a09a22391822c00c11ad90dd67c19800c500e63d7f3a79900bf4f736e89e054800c31184c617d74e900bd3d52c2aa09ef300bfdb09106db3f4b00b9c3908aad07dae00bd033583f982c8a00b54b42c4fc2f70f00b3d631fddaf421e00ab4526dba70098b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨302,102308,0xb95d7c7c9f5ef3f00b9681dc9c1a3b390000000000000000000b5ad68c6fe215f100b5ee50c6889e3b40000000000000000000af3ce2d78a410f000b1250c7d6759cdc00c1eeaa538b1cc8400bd49a492ea7a67b00c12e3bdfb888ce400bb83ff4cee59a8c00bf4124d6dfc2ea200b96f8632c773dda00bd1c8ec50773d6e00b70cc7370fa7eb300b9540885de528f500b19d788293e628500b127f25a545e80300a77dacb81dbc8f6⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨358,102454,0xb5aa39b0adc2652000000000000000000000000000000000000b31cb4616ee377a000000000000000000000000000000000000abff0b3dff6e02200bf246f1233cc15a00b982b233606516200bd6592f0069cb0b00b7c83e9820e1bb300bb7e337d6b056cc00b5b3f445e819da200b956c3491d87edf00b33eed50f5ffbaa00b59fbfb9135791600adb5432d0462ba800ad5619db546a3d100a395b1cf881e892⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨446,102618,0xbb5f25532902ef600b5cc0b9e478649f00b9ac665820a5b5100b50eaf0878e4d2800b7c78cf96c5121f00b3006c65e29950a00b5913d6bdd77e0f00af65c0068bf581c00b1cbccb42ca689900a9960ae64d8eb8600a96acafb0fe85d8009f7953e7965d031⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨316,103710,0xaf1200449182a8900af1b132a106e01e00af2108c6b9d29a900ab36641e44088e100ab68faab2887a6500ab85cdb72b206956aa3552fc273948a200a57bd4e5182d5d600a5f98664cc238d600b7a7e355204052b00b3118287465f26d00b5fe308298a581800b13cba63bd421d300b50965e9fe3cf6b00af25182a5d1e3c000b1c2db911aa9cff00ab981831aec5a9300ade102aa098c92000a72339a539ed3df00a593fd81b8af84f009d051c2e475fd12⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨280,104620,0xab432ce4953e4d500ab4cf922058a4eb0000000000000000000a784143ac84d1ff00a7beb593640ae080000000000000000000a112fbc98cdc0e100a3008f43c662ed100b3f32742d9a52f800af3e78f9edcd68c00b32a4c91430f81300ad6eaca34d1d37e00b13611bb86fd04800ab53cce1e50a7ce00af0cac68ab903dc00a7e5c4967e610fa00ab39428b54e11da00a36b44d6a67483b00a3074eddb359e67009946211b99ebcb9⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨324,104712,0xa78a2c162214ffd000000000000000000000000000000000000a50150bd4e6dc440000000000000000000000000000000000009dc255219d157dc00b126eb53200c02d00ab75aa95b0f5b7600af60d89959d38e100a9af5a16fcd390f00ad70f381da657bd00a79327e9ef1b6b800ab4382c442096e800a5203bcb70a8c5b00a77f2292f9791bc009f816d1a94fa1b3009f3b208e50cd173009565ccdac3805d8⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨416,104847,0xad61bf1a0f1485600a7bc7dcb74bbb6300aba66a44e24303d00a5ffeeaf6c5c11e00a9b7984e9bd2c6300a3da948a42c8c7400a77adce37a5f9ae00a1440039c5016c000a3a8f5789e157af009b699dc42b72ce3009b50e25bf68a6e100915439862bbf5b3⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,105902,0x9ffcc4f51686a6000a106c80cba3392200a10c4bd39485b1e009d1b4999dd0ed78009d491a6e13f15dd009d63355b520f52f6a9539835eecccc3f0097577d4fd686d900097c76e2d3f6c1e600a9aaf5beff85a7500a5087bd08ec394a00a7f756f99f4928b00a32bff29fc4fe9d00a70084f8ed303a500a1100da9194cb8d00a3ab38e7d49791e009d73c61a35d8db9009fc039189d90a0e009905f83551b77b000977e3c939f5bb54008ddf22265152576⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨254,106736,0x9d2d8caa9baf8fc009d36a2a7fdc56e9000000000000000000099651823c9b242700999a5e3ddf08b8f0000000000000000000930041af47ef0570093d614d4ad47bb500a5f74932c42718800a1349790f1c532600a526e5ed765156f009f5c69fcc4e13a900a32cbc0baf45b05009d3cf7564dbb9cf009fffef49f1c0f260099bdda5647732cf009d263430ddae02300954a90f5cbf5bcf0093f8575566d4df8008b2f596d0581457⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨295,106720,0x9972255e191ebe100000000000000000000000000000000000095dd6f64d4b9b5e0000000000000000000000000000000000008fa737e4034bcd400a32a1f28c9c07f8009d6b60ac4b53be200a15e1ac11d20996009b9bd88e38d42ed009f67aa026a8642200997a819320b1609009d3654858561b5e00970aecbeb5b5d1a00996b2eedcb298f600916463a613733c70091319b4784979b50087520d2d3714e27⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106745,0x9f66f0c53e0bb120099b25ebdc750a3e009da53039e2ec1d60097ebc54e2056b5a009baf3cb9d1479270095c10a85c479d7500996e70d3a8e0c2800932f5914b5d2ea7009597a2d0a5aee31008d55b804d8bb199008d4a6cd6e05473400832e364b68d524f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107391,0x91eac7c6904c6f40091f9fe1dd56383000930212807edcddb008f15784d45f0a9d008f3ed7d0b421935008f563b6aa9748fd0087319351c3195b800895dac2035457d80089c050a4281b997009bad7f84f6c7f650097033e45a0756c80099f39c8dbd2a5c500952240e804a4ed60097f7e5be5ed42390093056f08c3602120095a09314e879115008f64ee55406719d0091b788b16a53c800089fee0eedea311c0089596d3f3955ae7007fb90621cde991c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107640,0x8f1b013c7206ce7008f23700d93a774e00000000000000000008b4d771b597a88a008b7ed1be43b15c00000000000000000000836c1f181e709fc0085a2d8c9aed19120097e841cc0caef64009325f26b7ba1ca800971b58882d07301009148c8ba9c8332a00951ea9f370465d1008f2939a08dd7f0e0091e4655972bf779008b9f28f7788175f008f13b9c0cf5388b00872a67c7eeea29500852a21357a0059f00776e7f0d78ec061⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107407,0x8b42f63e56ca98b000000000000000000000000000000000000878f91ab135b0110000000000000000000000000000000000007f8b69181f5248e00950e03349268a1b008f4504c2656cfa700933a37f371f4cf7008d6cd735d47db8700913f29d6a8fd6c0008b4a8b19696551c008f0e696d2564a3e0087c38c65af29755008b2d01c288eca370081f9dd1f068ff1c007d130f91e3b4426006fc451608558c9a⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107671,0x912a03967365c9f008b66552c30a5b03008f58e0441faedce00898f13fbf82805f008d58e8ecfc8fb0500876068539140cbb008b17c7ec5aa69da0083b2ffaaffce96100870f500c7ee736d007bcf8bf0f1d2e800073b4533bb541fdd00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109518,0x83343678779646800834481ac25ecf2200834dbb6ba526d51007df0a450e95a43e007f426d097ed3b83007f66e8c1ad09d0000731e638803e436400775e35e1a8a087f0077df6dc60e1fdd5008d3eb16df8732d900877c7495f68c5f9008b680b7f8f37f9300859b056f0fff15d0089572fc3bdb21b000835404aaed9f7790085fa5e450f2685a007f7df5242fe28ca00817abc8e857bb8d007915e9326743a060000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112156,0x7f2023800e60ee8007f2e5e1a66a07fc000000000000000000079c1946df06f091007b2751b4c66ead800000000000000000006daf70bb9e11f2900736920481ce867000893de51b54e0b2b008377aa03474baf400875dcdb86dac96100818a032bd19ce5900854283b93eb42c7007f37cdef01ed7e30081d0b126687ac67007b52c77e0a23a37007d7b067cd7270c800751e92b451cf9d70000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114051,0x7b0eb90699424c000000000000000000000000000000000000075d06a83457f8d100000000000000000000000000000000000069bce34865a83fa00852cc1743f74e39007f60d8b10d7f0e700834567b17d2ce2c007d6b8bbf0780926008126b7d1ae6ee5f007b1980384cc3996007da4d6090c301850077272c1ebabe214007966081db7efec0006fafb7cc62e6cd00000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115333,0x81135a871b6e6f0007b4179db58c23a8007f26409ed1e02820079469e10af8892f007d05adfd96ed1b40075ec3c6d54b9966007969249650e7b290071cad06369bdf2900751a37aaa53b1cf006709ed34fbcd62f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 110129324343837678470899606368980485223186239566097029645705138

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
