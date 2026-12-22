import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N72

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,72,27⟩
def factors := Factors.ofNum 4253 5065 4402

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d33e2603b32053600d33e2603b32053600d33e2603b32053600d53e2603b32053600d53e2603b32053600d53e2603b32053600d73e2603b32053600d73e2603b32053600d73e2603b32053600cf8daf849fe868300cf3e2603b32053600d18daf849fe868300d13e2603b32053600d38daf849fe868300d33e2603b32053600d58daf849fe868300d53e2603b32053600d78daf849fe868300d73e2603b32053600d98daf849fe868300d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨41,65538,0xd5d72243ea3c70400d5d7e0a75ea889d0000000000000000000d73126578d150b100d733ba63920bc430000000000000000000d754dc8cde58fae00d768ac625b1f3df00d91255b05b3fdd900d50a9530412ab2500d96e30af4b6615b00d563fd4697a217500d9e85d5cf78dcab00d5d8625d3bdeacf00db44f13ce33738b00d7355d3b27a998500dba918db92406c400d774cc638738ce100dbcae9c43dd11c800d325ba369c6be060000000000000000000d71e3184c26420e00d71ea73bb0379720000000000000000000d7727038a437ee300d775a06ac11b4570000000000000000000d79c2aa6eb7f41100d7b4aa57599a2b500d5721b8192c203b00d544134bbc222d800d5edfc959411b6e00d5b0aa12581f4c400d749427d3ce1fe800d71ef76e69e538000d7b59417367c19500d777a658770e40000d91c5c9882746db00d7c3a8aaccb287a00d91fd78ca821e3f00d338bc893521f66⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨52,65538,0xd73d844dc8e59e6000000000000000000000000000000000000d71f40308b4ecc9000000000000000000000000000000000000d529b2fb7ab53e300db392fbc6943ee700d71ffcea2e7b86700db55119d1688e5200d737af6366a034600db65ad5d09d4be000d73e7b4848fb15d00db5d5a2c863a28100d7239831b96344c00db18ea5e3b0592800d55500e573520d200d76a9ef0b4a876300cfcb24a22f3891c000000000000000000000000000000000000d781b5e3c3f358d000000000000000000000000000000000000d75c7ae3fbc65ee000000000000000000000000000000000000d56555b1f05f56300d7ab9295f72bd2400d75e1d97b27b3e700d7d23de97ce0ebc00d77ad7f98331b3500d7e9a9f82d7ce4500d782e74be6f5e4600d7df533a3596e7600d761d9f6f1518ec00d780a0c260945de00d59ae23a92dcbdb00d3d92d832e7a42b00d10d797aa92fa28⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨155,68658,0xd7cda9ef946c1b700d767ff18333e28000d7afba16aebeaa300d74b034bc5931db00d779e5b782bad2300d71339363683db000d72a1e9b7d7a1b000d58542e3dfbefc600d5703230d71ce1c00d35325244e8194600d14d826b81bfd1d00cbff3b27ed855e4⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨353,75406,0xd5155c88acd5d8d00d51a3b22a7eb4fa00d51d6dde19751be00d32664fc130a76c00d341ea9cbb84fa900d351991d5d4223600cd319fdd0138c4d00cf5a3e34b2cb26e00cfc33a4e1ad1bae00db19f3594e48fb200d5de4b674d716f700d9db28696ddd53700d58b57c5ea5fd5f00d970312e4b6924400d51f9baa1243e9f00d7f6a88268bef6d00d35b8c92f2c3eab00d7010d34b2e6c3400d101bd59cb2beca00d112b3768fe0ca700c76eb641665891400d5133d6920efe0a00d5181c031c0557600d51b4ebe8d8f23b00d32389871bb9e0f00d33f0f27c43464b00d34ebda865f18d900cd2610f653ba65e00cf5476c15c0bf7700cfbd72dac4128b600d78713372e23f0900d5db03566bb02ce00d74ab79a38d230e00d588988ae63b63600d700f7e4be01ab400d51d7c8a865df1b00d56042d7c44334b00d358b11dfb7354e00d36929e1602f42700cffdb3403f98a9b00cd682310badfe2a00c7589c9e36a5b62⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨525,80231,0xd1ef9601dfd82f600d1f7db8be279ccf0000000000000000000cfe6866689b278b00d1083e348dba3bd0000000000000000000c9f601398e4aa9200cbdfd9e40d1fc5100d9297bf34c1c58800d3ed3bb110416bd00d7d61e824b2080500d37d1f0e6e3c86700d75248267de33d100d1fd9316c3a5df400d5a8dd33e5ddb5e00d1160f8f005a03f00d3848b938c1e44700cd4bc954d8cb95200cd01a1cfd53333f00c3d2fa3efb6357c0000000000000000000d1e6eb8b67cef2f00d1ef248622f4bbc0000000000000000000cfdaf8db06ab2d400d1025a1cb7b99370000000000000000000c9c8f26e7da7ddb00cbc78acc5d83ed600d59e62a8c25dfed00d3e6105e8d6315700d548c30c070199b00d3774c14d5867bf00d3da734b7134a8f00d1f4d38277c97bb00d32b41fb8b14e4300d11018dc138168200d112a1679af34e600cd3f16571f9ad3900c96011d88503d7b00c379b4b834f9722⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨489,83759,0xcf8cb50fe12ce86000000000000000000000000000000000000cd720e0df5409e1000000000000000000000000000000000000c7bb37f371beec800d70beb6307ba70600d1b5206e904ec4600d594a6b179316d200d141c2573d2653a00d5132115577827200cf92410f9a2bc2600d3411c3ec1f38d700cd8d7e4e136ec7700d105e3ddcbf09e900c9765ea684997a100c9487c61f93b3c600bff849bb0ca07bf000000000000000000000000000000000000cf80044d860c5af000000000000000000000000000000000000cd61a6b2c713478000000000000000000000000000000000000c7820def7bc25a900d3764c5c0c0342800d1aa4aab5ce59ef00d31bf3766012fb900d13911a9e332b4300d1835d14280ff4200cf857c54d2473cc00cfc683e56fedb7c00cd7cb6ab05f68af00cd74ad37dab62d300c956a8f6d67278500c5c3ee23134afa200bf89f35801d7a81⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨405,86862,0xd12c944b9e3e9df00cf4bd961a578f0800cfb6fd2e8795f0c00cdd1f723569f30300cf1c758c3c18f1c00cd0eb1dbdca227400cd36c0956c3057c00c9d85443f4dc1b800c9c47873a11ef9400c53c6fcaa3d5f4100c31104e5612cae100bb64b74f4053757⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨273,89918,0xc943743e739505a00c94d086c07ef30400c95352f140fc16c00c5afb271aadf4a100c5f27cc1607d2ea00c70c4591e9181e78ebf189ee6654fa0500c136158b99ae38100c1980a14b08e64e00d127e7c5020513f00cbd53111b6a5d9300cf9bbc04f7fca6b00cb3b38e192e283300cdf40bc8e49069600c9579c2ddd81a0400cbf103ed311100400c71858a7666ecc600c935052deca0e0d00c1d3fd21168b60d00c13aa9757c9683f00b914b2cfe793cc700c94441dc8a25fa400c94dd60a1e8024e00c954208f578d0b600c5b134306ae266700c5f3fe8020804af00c70d06714919aca8ebf1d588cb757f2800c137aa4a132b39c00c1999ed32a0b66900cf77c05363c3f4900cbd62f6bb1a043400cf06fbdb8a80bbb00cb3be5b9b9fd65c00cd40f80ddee584d00c95869cbf41294e00cb421c025b5061000c7191986c6705a800c798dbbccbaaa9f00c1d591df900862900bf9cc62c617ce1700b9174c04b501838⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨385,92162,0xc59589e8bbf299f00c5a0ac3ac6ec94a0000000000000000000c31b841a4ce8da400c3431907b0f433c0000000000000000000bbee3f82d0c312700bdbf3fd1144cd1300cd83064909923c000c92fc7e99f1419500cd06ee2b688165e00c78e63e2e44dd1200cb3872c8569c0e600c5a86b338d0fdba00c9362d53574669a00c35d70563716e9a00c5a2186501bfd0600bf341c9c1829dff00bdcc8d599ac31ac00b586438d7e2ff8f0000000000000000000c5a0936cc6add0100c5abba8012241cc0000000000000000000c32574c7a2bed4300c34d192b7958bc30000000000000000000bd0a9cf70eb56ba00bdd55f4e69bb2b200cfb0cddf5d3c0fd00c93720e2953575d00cf2608077af5f4400c79812cde2a43c500cd5d681c191ab4000c5b37cb62680e4700cb5adddfdaf135e00c3677a49e305f3300c7d38cd7b45cc8d00bf3f5280e3d2b2400c10183b8ee0cbf700b57bbf6f2cd8b35⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨790,92950,0xc30378f39d0e87c000000000000000000000000000000000000bf898762769ae7a000000000000000000000000000000000000b9b457296e4939800c9e75102818d40000c57d27d1a77790a00c948e56b49a15ad00c3f12ed38a7b62c00c78601df0e0bff300c308e0e7d8b9ccb00c585e46d0452e9c00bfb45eb1c359d3600c30bda6c6780d5000bb625c7168ec24500bb2c5a7c65eb73700b1a71e73b858adc000000000000000000000000000000000000c31243d1926d33d000000000000000000000000000000000000bfa716d0c4999e9000000000000000000000000000000000000b9fe96a95c1cc6d00cd107ac7cab81e900c58f84ec22e501400cb6fccce626ef8d00c50513ac182213600c9b423c7b86d5a700c317c2f9930b63f00c7b402da097dd8600bfd27aaecdb292e00c52b895a8a1f0a300bb8aced5df4603100bd4fe1906cd9b5300b314a7ef87cbb95⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨868,93145,0xc9542b3608043b200c3003abc18621d000c7ca226dff5bf3700c14f24fe870dde300c70e841f798022200bf66fd69fdecdbf00c50b10769bc879200bd25699d36c09c700c16021bfcb24f1500b7c5a7225e724ca00b9778adcd99f97c00af3e90e6b7baa6a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨536,98048,0xbbe0d54a6b567cb00bbef0dc9a902c4200bbf864c3166943700b93d84a965d06bd00b96a400c035ed5200b983bce3d6a949200b1efa1a6af934c500b3e96082bceec2f00b53d9879495af0500c528182d031281800bf98261bdda5a2200c37ad8d87cc789a00bdf8a22c92553f900c1a96283f24d7b400bbfec1b783d3c0100bf8fa2e157be09400b993e952498a92400bbf96f36aa0ac5c00b56a37217b568b300b52c6b093df9e6800abe3c2d2a784c69⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨333,98960,0xb93d20192a798bc00b94565c3ac819c80000000000000000000b5bb7726eebd3d400b5f2c2b787c691c0000000000000000000af967530bafa2f100b162e67d9ff496100c1879bcee6c693500bd0968205f0d1a900bff15d69c4a3a5a00bb4649bf7a5c39600bf17162fb160dc100b94b27001af79c000bd0ad39ea05cdc500b70bbe80fe9e0d600b96822b3a48907d00b1e349247cc9b4700b1a237ea6e2074400a933f3635163b50⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨387,99099,0xb5ad0e7a29b1d70000000000000000000000000000000000000b33fd6bc6d35dd5000000000000000000000000000000000000ad639023c4ce04700bf034475cfa269500b95c680f6439b3b00bd494ca0dd1842500b7ace11b1dd0efc00bb72cb5521fb46100b5b556c01fbf43000b96433c90a60a9a00b35ef7f85aec39e00b5deec90d65cd2f00af1a801d27c342800af0dcbd7485f6d200a56a655133bdb38⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨457,99469,0xbb5bbdeea46844f00b5ce40865a671d000b9b78288c64911600b51ae11a4c6061200b7ea699ffef8d5a00b31cb158e932fee00b5ccc14cfc85ac400afb45d9b654aebd00b3248a9878e84e000ab2d1b01e143a7b00ab42ac9872762d200a184140dd1b9d98⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨331,100718,0xaf52cf71f4248a800af5ce26dbfbf40100af63803b3a0a9ee00abab56a1fbfd14900abe90b10bdf227e00ad0619d41f927df8ea53130dd484d9c300a734fe39a2ec95f00a79233d0deddff800b7d23acc3ef4e6200b330ee5c44893b900b7222d954299e0200b16eb296248e3b300b53c776f3d5409900af6802352f5af0c00b31f2ca8491da5500ad11418e158cbdc00af58978bbcded3400a7cb3f4edb66c3000a785934f4ba0225009f26a62ee1b7e5c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨302,101708,0xabb8aacd8fd905800abc4586836902e60000000000000000000a9271bc18b95b4c00a94cd1baf59a7690000000000000000000a3051c3b0bd9c4000a3c716f6d84fc4b00b52fdea0392727600af88bc9d70475c400b37737e0d04e5bc00add50778216b16600b19846b0195188b00abcc7865408cba900af78c5a816655af00a965e1412ece56700abe718f6e001ff500a53540759ccd49100a5146d235d7c74e009b8b1c570408d9e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨360,101874,0xa92701b2bf22f6c000000000000000000000000000000000000a5a8ed39add20740000000000000000000000000000000000009fd1098a8db8b6800b18d01d954b9aa200abfd081730bc69b00afea41eb46e7ca300ab30690ddcab31c00af0bde4cba5a9d800a92ccc286cf5b3a00abf29fa47f4514d00a5d303a5551019700a9449c1cf3ac55b00a16e8f88bb628e600a16e2936aa96dd20097d95c9ba042c78⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102118,0xaf06fd990aa77f900a94df3faffbf3d300ad43bf3feba88df00a78dfc753581abc00ab5fa50a094703c00a585b2cba7f8c8a00a941befae1610f100a322fb601945be000a58f5a0ca81fd80009d8d6164ec07242009dbb00a23bbc12d0093dd541683fb39c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102841,0xa1d408cfe33c5d100a1e13c7fd333c1d00a1ea0beec44e305009f27bc215278bf0009f4f6be0e73acf3009f65db64ec469de0097a28cfee2c113b0099b63ae16858c11009b14785a8d6401300ab5846cf433c73300a5b3f0aaa1c6c4e00a9a3d4f339a987500a500c53643d736c00a7c137e46202c6400a1efe18d21f0daf00a590ca8a056cb55009f73f4ea236279600a1dd7119f972f1a009b38d8ec923c0a4009b00f0d49ee18de00916c064fdb96c0d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103115,0x9f320cc21e7b03d009f39d6d1b2d67d900000000000000000009b9d42683aeb280009bcedb6c28efd2600000000000000000009571580955de088009746dc6f71f01b300a7b6f8eef96eaa900a3159dd063bfd3800a70b84b9c93889000a147614a6649b5000a520151cf430bef009f3f2c6c3df86f500a307d54c990c65e009bef4c07ace3173009f552b0f837f7290097b132ca24a9e0b009770ea71ac2972f008df4ac2929aa3ae⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102580,0x9b8ac23b48cd1f80000000000000000000000000000000000009919cae2f29cf32000000000000000000000000000000000000930bbd3750e634f00a5110a1c59e93d0009f59891fe552df500a34e62a629fc64d009d99ee2756dce7500a16ac0076937267009b926c35f208a80009f4f22f892c5c08009935c885cd6fe6f009baef905dbcbe0f0093d26e7d07f4baf00934f64a665ba53100872496295e03cff⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102547,0xa148bb203b4a44a009b9f97b82d8fbdf009f91b60209c5fae0099eb3f0c4675ede009daf7b8822a7e830097d95efbc2950a5009b82be14546de3300955340d2e6ce6ae0097c16fdd67541ca008f5271993b6ffd7008b9ceb61c124e24007fb611a4d5797c3⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,103905,0x93d577edd27882d0093eb5ae434bc70c0093f7bf4e937080e008fd9f5e7569673a009126c63dcc4fe130091433a3d672e7420085c0c27af6ae836008b0383f98026ca9008b61dc32eeda8ba009d824ad5bb54c550097e5ab55cdf21d7009bcee3ef8f220b30097180e89babe6180099de202d5f2bfdf009500187697c806500978dfad40ad70fc00915533eb4ee81930093879078dd12eb5008b99a2d6cff02cc008398369d2d071a500000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,105928,0x8ff253d29d117ac00910371a9b919e6900000000000000000008bfa9da549a47bb008d37ef7356a200000000000000000000008152065acd6d97400870b9ab394695930099abb91680dc9a400950ab8099e037b80097f5eb136affdbf00932c9b013aae71d0095f9cc712e43e9e00910a46726c0fd5500939f2aafe8855a4008d5c1e2e6b76699008fb0ab3d3c055490087a7081cb7b98800000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107264,0x8d086e6427d0ea9000000000000000000000000000000000000891fd0e65eacebf0000000000000000000000000000000000007d5c8f85ebe7df60095c60b4e0c85b81009119a328f1b93ba009507156a1dd290b008f394d6737cf6c0009305953dcf9ac3e008d10f27c8893746008fa87e597de85ef008957aa5d53ff58e008bb5e8f5439263000833fea305aac5eb0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108389,0x91d4633f2ac47df008d213fb771a3f7c00910bf28f2253d7a008b3cef1ebec24db008f049310cd947e300890b153a416b622008b930d90fc33338008529807f35926a300876842beaef5c7a0079a0b23cc48aa0d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 23488683553363505234336905818522437892483227010785671132029492615

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N72
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
