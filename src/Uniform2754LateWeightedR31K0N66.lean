import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,66,31⟩
def factors := Factors.ofNum 4265 5142 4425

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d342fc2fd453a9c00d342fc2fd453a9c00d342fc2fd453a9c00d542fc2fd453a9c00d542fc2fd453a9c00d542fc2fd453a9c00d742fc2fd453a9c00d742fc2fd453a9c00d742fc2fd453a9c00cf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨48,65538,0xd5d37f0c085216e00d5d43d6f7cbe3070000000000000000000d72e9370380d1b400d731277c3d03d460000000000000000000d750d33432f8a2200d764a309afbee5300d910473d77a3eeb00d5089733823c01100d96b6eed0c82e5400d56150e2264f78900d9e49db56c0603200d5d4bf2559f453a00db424b5a34d87d900d732ca53d2a1a8700dba4f60744b270c00d770c30adbd875500dbc2f07d40b930b00d30660f490c09490000000000000000000d720b61e957979600d7212d9fa29d13b0000000000000000000d775707720e017900d778ad11b79b5240000000000000000000d79e2a79d3831de00d7b70982750682500d574eac87a9ec3700d54702071fc322f00d5f1b889f659dea00d5b48fb4ea4664400d74bb2c87225eba00d7217f0a79e6fee00d7b89ab33f4cc1e00d77abadf1b0e54600d91dda3ecf6ec2200d7c6422fedc319b00d91ec203b5b084400d31a6837f3a070d⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨60,65538,0xd736dff75a1c58c000000000000000000000000000000000000d7177d508d86e43000000000000000000000000000000000000d51820e96ff63dc00db33e1ed4e8f57900d71b0e365699fd700db4eec7d67dc3b200d731f68ec8d919f00db5e80e985e52d200d737d51c5fa1ce500db54d8fcca432d800d71bccf069ee11e00db0e99a37f2731000d5430d6da43f7ee00d73d2119207cd4800cf7f5a0f8762e87000000000000000000000000000000000000d77fed6f1404ac9000000000000000000000000000000000000d758b8dc2ac64a6000000000000000000000000000000000000d555e6f6d55c78a00d7aabd9639b66ad00d75dd8260ce4d5000d7d0d6386b491dd00d77a12c44d6512200d7e7327570af85500d781212e6dd316f00d7dadef1061528000d75e22517a1651600d778489f0f30b0200d58bc9a14c7fee900d3a3dc13971709000cfc94bb5e86e8f8⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨169,68838,0xd7c6a8bf3f0f2b200d762697b7ac590c00d7a7a55b7852e0800d74482df7df81af00d7709b3c253429900d70bc2c832962ce00d71fa4c7c64d8bf00d574d58598efddf00d55a947adc35edc00d33615311f9fbc000d116e5c4dfdc09b00cb90ef07cd517b6⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨346,75796,0xd5058211abfffd500d50a3ede85d1bd400d50d5b66d686ee600d30e69fac28d58e00d328c646458576400d337cb5c6447dc600cbf9eee9a449c8800cf2f56a4175058500cf8f53a6aa7c36000db0fd5d32f4c80200d5cc44be320cb4700d9c7315d93b22e000d579b4e7450d48000d95d58b7f13119800d50f7a12eec4e3700d7d5b910ddbbf3a00d34153509aafbae00d5d2bdc124c0b1e00cfca1289a716a9f00cfb4ed04c2db0f500c7245e99092d1ba00d503b5145cef3b800d50871e136c0fb800d50b8e6987762c800d30c06d9e8e7ae100d32663256bdfcb700d335683b8aa231a00cbe73d296d92c5200cf2aaa3409a297700cf8aa7369cce75300d77ee9ec30e6e5c00d5c9710597c1d6400d741cca0eddc59500d5775a8679f0df600d5ef618c7e69d0200d50dad159fb421a00d54e866e80779f100d33ef02fc10a10000d34d8171d24202a00cfc566199968e9100cd23ac21911b27500c7143c7e7b21b3c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨503,80754,0xd1c577ae199905700d1cd527900c2a920000000000000000000cfb252fcbea319600cfd9967cb5758160000000000000000000c99a6e1cb7dad4100cb9a60769b3717d00d9172a0e359c36700d3cdb69964ce9d300d7b5cc7877eac5600d361bdbf0c8869700d737ad035a2c88d00d1d2c0b930b3dcb00d581a2a10c9222600cff3781fbb4c8d100d358537a670ba8600cd1fee1b476ba4000cb9c3ce5b3b329400c36d9175c8046040000000000000000000d1be57712d24caa00d1c6279307c060b0000000000000000000cfa903a4e8f859e00cfd016264b7c1160000000000000000000c9778474723cab700cb877b1c8b4e1e700d58af57386df5f500d3c7b1e9992304d00d536ffe88df74b000d35ce416906849800d3bc1995a2c9f9300d1cb8e8fef49b4600d31403b8e30b8ea00cfe9d8b23f2098500cfeedcb4164cef600cd160aa939d5b0200c91e6fa07210a4300c32c67017efb783⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨483,84297,0xcf61aadd884652c000000000000000000000000000000000000cd42d364420078b000000000000000000000000000000000000c76550fa4d9a63e00d5e93b0a95eae2f00d18e15c9019de2a00d56eb250ef91e6600d1229d6b5f48b0100d3ed9f0df93fc9a00cf66ccb99e99ace00d31c1fce42bdd0900cd5bf7d89fe97f400cfc5081255641c300c939bd7e1138d9100c9017d4b8ea7da500bf7fd07390e09e6000000000000000000000000000000000000cf578cc13a6f247000000000000000000000000000000000000cd36002a27234d0000000000000000000000000000000000000c73a1c3f07985c600d35b18e225b75fb00d185405df5b8ca600d30561a248ae86e00d11b97dbbd418f000d16102db1cbefc600cf5c9e20780363c00cf989ed35495f7d00cd4ed6683de464200cd47abd038537de00c921ae0581f9fd000c568295b927f2de00bf31036657f472c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨423,87371,0xd10faac245108fa00cf27df65e31682100cf89fa6d5f11f0400cd9c612790db78700cdf98b4c6674dc000cbd9902a4a3b02100cd10350f5fc469300c99514a039665a000c981def1b4cc92700c3fccb8b5ed472800c1a58b02b36dcd000bb064ebbcd8ec98⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨288,90444,0xc9136a4371e515800c91bcb3a48405e700c9214bfa93061cd00c564cfbbe15afea00c59e17a597f564a00c5bebaf1c36cd2982bda956189551e0200bfe785bae42174d00c14283024c0fe9900d10256b8328fe7700cb98a5de3d7f3f500cf64ff111948bef00cb1068c60830a6700cdad2d30c4c794600c9250bc063d299400cba3d6920708e8800c5d370eaa631bcf00c7f8468ceade02e00c172b52f52bbc9a00bfd281b7f7f3c1900b78a361c101334500c91418f10f9aa3c00c91c79e7e5f5eca00c921faa830bbab100c56611ccf7b72f200c59f59b6ae5195300c5bffd02d9c902f82bdb0eafaa61125600bfea08bd10f4d4900c143c483627999700cf4af19fc5bfd2a00cb9981675a5119500cdcc21e646e4d6700cb10fd083fac84700cd15fe63991468b00c925ba6e018827700cb12b1a0d108def00c5d4b2fbbc8ded500c7516c5185ac3c500c173f6b0692579800bf3513b58cb4e3f00b78e0a3a1dbb6a7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨378,92756,0xc54ffd449b0fad600c5598dfffc4976d0000000000000000000c1c6d6e8628de1200c304d3f49037ca90000000000000000000bb758c9212ce41200bd56f46b40e24f800cd49cb7ef33e86100c9022b53e04ab9600cbbcaa51acf4aa600c74f9b00f04b8dd00cb052f7e63ef99b00c560363a248cbe900c7fdb60b2b8b0e700c31b13c598869c200c54d101fd29cd4700bdddc2236f7a72500bd52f009300a00700b5130c85676c8b30000000000000000000c558a8e50f8fdeb00c5623daa883a7a50000000000000000000c1d63a66f8e627d00c30c929cd9325200000000000000000000bb8b691ae80bb0c00bd6797221b05e5c00cf73e7aab8ed91e00c90807e98c3ec3500cdf57150faba27f00c75748bebc2b51000cd2688fed75241a00c568e8a535860a800cb1f659cdc552fe00c322da9f1c242af00c777971ee2d13ad00bdeea17588d199400bf7e370f5c5c47500b50e6459f868efa⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨804,93615,0xc1a26c7a4e0bd99000000000000000000000000000000000000bf34174e5a7de40000000000000000000000000000000000000b94147dcc6f68c100c9948b5d42d895900c53b79872220a3a00c90ebe6304a556c00c397974812e7a1800c73d2763bf54b0200c1ab8459061ad3900c537a1237d8d9c500bf57a560b4740fa00c1a0451df0ca81200bb0a5a189a9217800b9a825db4caaa5100b121cc446b1b92a000000000000000000000000000000000000c1b8eff4bd6da89000000000000000000000000000000000000bf4a2523448ba8d000000000000000000000000000000000000b9734b6c91bd4d300cbc832e8bb519cf00c549bde340145fc00cb315052494d33400c3aad6acfe655d200c965a65b4bd2d0400c1c22c668a5965f00c75f6b86b5a5a1300bf6e20af91bd88a00c3d56bf133795c700bb279b85341fe5800bbde4e30bd04af100b17a645de099df7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨892,93842,0xc915128f1a9fe1500c19accf2ab6b6b300c771ebe9446bcf500c109f874e8890c800c5af73816a08f4700bf183b903b543bf00c3a28276095556100bbbdc9dbe42c03e00c10bebb2ff9143b00b743bb13149f1ed00b90383ff43c36c400ad9e84519958a07⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨534,99020,0xbb6d7071eeae6fe00bb78a2646654ff700bb7ffcaa0f2abb500b7d18623f3d5b2700b90aef684aa8e3100b91e68172ebbc5e00b154dc05ef7e90c00b3542692c74242a00b3bc7fa412cc83000c3d46c6be1f11e000bf41149fdf92e6900c32848c907b39b900bd87fb473292f4200c14775041681ce900bb84ff0b2e3d3bf00bf2cd3004a15ff400b92ac33116ada3f00bb6dbfb362dfd4700b3fc5c42b5600d100b391ae18415778500ab34578d55d711a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨324,99945,0xb7d29cd4fa693e700b7df558d53965260000000000000000000b53af42dd1da0de00b5646919f00aa5e0000000000000000000af0d0bf8b92f5b400afe10a4fc3227c000c12bb774f23e44f00bb940c12162311f00bf785c08570e3a500b9ea7b0f793501a00bd9fcfdf13db34b00b7e83054a9f87c200bb85336b9d54ec000b57ff84b9fa4a4f00b7fc20d2639366600b14b729128d1fd800b10c0e43e0bf6a100a77f4619afa70b7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨378,100061,0xb532395caab9e59000000000000000000000000000000000000b1bac5909c3627c000000000000000000000000000000000000abcbac8f28984a700bd7fdbbfb0e961600b90098dad80237700bbe23a46b21bd7900b7380d3e8559f8800bb0b81a645d42ae00b5386d32e75057100b7f8118e1d77c9400b1e88eeb2b62fe900b54902fe5c32e3600ad76ca20b373f3e00ad4fbf23c59e45d00a3b2f1c639ef3e4⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨457,100375,0xb9f25c5719b5ec000b549b0898b6fbc100b937b5df1bf2d3800b38eefaa3808e7400b756f9fb81d425b00b18a824b85dad0100b53c2c23308568400af261c0ee36ff0100b1851a8e26db13900a97d56f82f48c9900a98309317b92d7b009fbbcace27fb61c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨322,101610,0xadc5c530999793e00add3bafad51ad0000addce62491afa1800ab1487db754c9fd00ab3e1e9f474f15b00ab55d100eadcc5882a36ed334815db4900a57b029803e024300a5f10e79aca3b7a00b743b38f048de6000b1a57b5977d01f900b58ed8f4328283d00aff518434285d3b00b3acc6750ebc49100ade3253fd25024700b17d2b7ea60a58200ab64da82fe28a6000adb87b0d910ffb000a71ca6a5aa7aa1c00a5c9628259e40b9009d483275a058174⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨293,102616,0xab1dccd9b03e14600ab25b5afbd5b72d0000000000000000000a771a2ee56b8a6600a7a38c8a5cc1fb10000000000000000000a1332d66224694d00a30f3ce324c51d100b398b7dfdef4a8000af06f6024631d7800b1f37fcecfde31000ad366c5afee272500b10bd3b20f17f5700ab2b371e9bc872a00ade46ab30fbe31d00a7c4bef12be894600ab2ee90bae4680f00a3758e45aee6ff400a33ba394b20e8e90099ae8bb9e87fa73⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨351,102788,0xa77341a613b2911000000000000000000000000000000000000a5032a3dce6caca0000000000000000000000000000000000009f09e8aceb1fe1000b10295e4bb31c5800ab4a2ac082151e000af3c0e4052194a000a986610e278ba8900ad547c1efa22c2800a77ae6b42dd4a4f00ab36d8ee889c75e00a51e7c110f5d89400a7889fe2633714c009fab9a4052338d1009f9030479a1591e0095f5b3ed227b7ea⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨416,103008,0xad4c24fddf42ea500a7a4290a2f37cfc00ab94d5d01b682da00a5ef32af3fb67f000a9b1b363c3b104900a3dc8437fdabf8900a78554076f53df300a15a06f8566200d00a3d44cfbd5c5671009bbeb6c08fabf47009bd938ff02d07be00930a494db5682a4⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨279,104044,0xa1139509184636a00a11c036069a10b000a1218ce9ce360fc009d4b97a9f145b97009d7c85d8a72e9fb009d9867181bf6add8295c581b50539b030097c78548c5b80dd009928e6ec431af5600a9ad38bb052819500a50bb1c8e882ae800a9025a83872f91900a336f57062f412500a70f8772e7b033300a12552abeb2005400a3d923ec8ee8093009daa1822c06798200a10e71edbb0ba1200995337a45cb7d90009924afa11eb483e008f9aad53da18f89⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨261,104779,0x9d5f2ac70b72291009d68c19a090885a000000000000000000099c30b49f7743f70099fe44adc0124e700000000000000000009382faaaeed8d5200954de7213b2b87300a70f25627a0686f00a14ef7ee651c59a00a544c7cb20da5e0009f83b793f20aa9200a355e9cf53be4be009d6f6e34189186800a13084a3a7c88b5009b12d24f55ae644009d7a0ae0f49a2930095c6d944af976ea00959be230f1f6500008d136d32da928da⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨317,104695,0x99ceb035f493b8800000000000000000000000000000000000097417c5dd395b920000000000000000000000000000000000009154836081c7f6500a35957ed1efa836009da814ef55a76d500a19ec41ffea7d77009becfecc04f9310009fb7f698f48be570099d807b76cfc9b2009d8cd38fa0b891e0097623804352284f0099f32685340ccbe00930bb4d41f9295d00930bac0e407964e00894854ff2d6efef⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104720,0x9fbffd9ccb2d2df009b10f144bd8e43d009f0ccbc3c1e819900993cee0d55cb953009d1c2e1cbd353e400972da00e18bc5db0099f97cd979309d20093b4a82ae100b56009730295022ed3b7008f20de341dd0053008f4168e6a8ed9a400854bef8c4c9439f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105306,0x9355114bd36389000935f49298da78980093661adc1fd1123008f963992342011a008fd1c79e3e93f5d008ff372860a1c9ef0087842507594d295008b0778636298171008b5adb4e000f4ef009d1750cd88e426200975304fa0dec72f009b4bba0db51c9e50095849c20cbfb8f4009958753b6b0a45300936a9eea5ae0c91009728be7c11bc76c0091044d8b16600d600934ea4d1a25cd2d008b8fbe7d04461260089d94cbf0f9c994007da70ff6363db18⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105908,0x8f8bef140c0b720008f9784916d799cb00000000000000000008bdf05757f9511a008d134acee94fe8f0000000000000000000835d1516c73c2330087164376c2d85e500994477268c3307c009388687fd77f65d00977f4e3a162f91d0091bfab18a6707c900958cc0d454fcc04008f9f762ec6cb7fc009358a526f4f8e03008d2abb702ced48a008f9261f76326dd30087a6e2e7db60517008331b49cc93800d00771e59679273907⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106206,0x8bcabb1750082eb000000000000000000000000000000000000891b616140e80860000000000000000000000000000000000007f60a30ddad1404009574b035f5f71dc008fc229841361c140093b6942bad65c68008dff51c1f135d780091c2db0df869744008bd54065687e06e008f80fc52f439355008940f51b8b22297008ba765688bcb6e4008345ee90b300044007b14a383594086400000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107212,0x91a3d46c7dbdc30008bf91c70b1602ac008fe76f8bc4538d0008b1a063e65e3c0f008de7a8bdb43fc240087f1005380dde1f008b87c52f4409e7900852b2aaee44e726008769bdbec2afee7007b99d40bbb193330000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109819,0x83a50c1cd752e360083bc06c5128554d0083c9098ca3fae95007f3537df1ee94d1007f9b25ffd6c459b007fcd54a0b38c47b0071fa66a58460e67007735a04b9b39c6a0077a7deb50b2b973008dc113e5351902b00890b6d2c51dbfd6008bf8e1a6cde33c100871efadd416a8180089db829b295770f0083d1e71333519d2008753df6cc582f3e007fed0882372db740081bc47fdf05bddf0077eb68ff93cba400000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113278,0x7f757f7da1b4717007f89359e56c4637000000000000000000079f7072f7ebd53c007b59d24512404e000000000000000000006d7d71531f2c99d00733f46dd7387ac10089b74662e003b1200850222bebae965c0087dcfb3b66bb6bc00830a4949b42ad7a0085acfa5cc0f67fe007f9646a274fb1be008325c3eb7263815007b93e435a871a75007d9e8314b6f25170073faba0f3038ffc0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116005,0x7b48f66cf8c0f7600000000000000000000000000000000000075e195c125b900a000000000000000000000000000000000000698954eed5a930400858fe552f6eab62007fd12604f0acfaf0083a790c0af445ce007dd308af21039c700817205a6ffab2f0007b576fec32931c1007defe5d6e8c7a7b00774264894fd7fce007972017c2592225006f7db0279cbe0270000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117967,0x815ac88ca0554d0007b906747c1bbe49007f68ac1492c59a9007989e0a79bcd4c2007d334633eddba4d00771772957bfb69600798c811137e8cdc0071c9259e94b7b460075190a7cf1742e70065d63816f59b33f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1623177567400015657141401286643198569613693713853724030607944980

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
