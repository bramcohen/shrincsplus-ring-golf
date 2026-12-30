import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR32K1N24

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,24,32⟩
def factors := Factors.ofNum 5607 10967 6336

private def p32 : Recipe := ⟨0,65537,0xd1ae8b73c24c40500d1586f8fcea366a00d3ae8b73c24c40500d3586f8fcea366a00d5ae8b73c24c40500d5586f8fcea366a00d7ae8b73c24c40500d7586f8fcea366a00d9ae8b73c24c40500d9586f8fcea366a00dbae8b73c24c40500d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last factors row) ck32

private def p31 : Recipe := ⟨787,65538,0xd7e2f44dc65413100d7e47a53b6373bf00d7e57a7baadb59100d90a60807b1a48f00d9107712cc291da00d913ef2050d3c1900d7237a34bf8db5600d785b396aca430100d7bb0345f921f2900db416e6ec68c9e000d735ee5fb71329d00db9ba76b67e856e00d78b440e32bd9f300dd00d3aba8b2b6700d7e62900207522700dd318ba0b8ee9ba00d91622a717522a000dd41c16e035e6a500d7dba3c51e1ac7f00db9b08a0cefc12700cf613909e39050f00d7e4d190787ead600d7e657966861d6300d7e757be5d05f3600d90b87d608149c600d9119e68592371200d9151675ddce15000d72612b128eb36c00d7884c131601b1800d7bd9bc2627f74100d9d6523b369668900d73700065dceea300db2d71fa90aa6e200d78cb2dbc9a1a5200db789284496bf0b00d7e80642d29fbcb00dbc0826e35cfd2d00d91749fca44c7d700dbd5cf8416b2a0500d7de3c41877849400db14f1976061e1900cf8648335911a19⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨932,65538,0xd7c02ad83533e2400d7c31acfe110d590000000000000000000d74fbe60306735300d75c73bb0f257f10000000000000000000d31197643cc236100d3c7ade2afe4c7800dd0d106477ca35800d7e6203676e141100dd1237649d8468900d7ea077c19e30e900dd07b475d3fabf600d7c51cc16157ae800dbc8fc503bc9f5a00d764a0c0b87f5a800db2b1f7444b6c4500d526a54a4feed7900d37e65be314fed200cb2266a3db301710000000000000000000d7c438272a0cb5800d7c72ae12dcdff30000000000000000000d7536ecd6799c8700d7602ffef0ffe780000000000000000000d31af66512640f500d3d1d98fcdb4ed700db8f2c52b75c92000d7e9de975fcbf3e00db97b8c55eace8c00d7ee0a24618b9f100db8907a275b27e700d7c92eb3e8301d000db55b4f5e320f1700d7686487c15b1d200d9bf3756303b87a00d52bf9c259ccdc600d30f69436ea6e4f00cb06b15d87a99b6⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨427,72505,0xd5e23af683563a3000000000000000000000000000000000000d512faf8161efa5000000000000000000000000000000000000cf65c21b546b59200dbb84f2fd302ebc00d77b36338ff7daa00db810787ab49d6400d745162e154a2cd00db33c7b7f75609000d5e6581aa88970700d9a81f8b5037d5c00d52015213ac7a7600d7951aaf19e9ce300d133639a539eca600cf58113240c064f00c58c1175ea12c8a000000000000000000000000000000000000d5e9a9a30e3a564000000000000000000000000000000000000d517e683871b019000000000000000000000000000000000000cf6e6f24f0831f900db49b707df9d0b100d7802b65f7cbb6c00db216930c3f4ed500d7499f77a5fd7dd00d9d052f9785107200d5edcf7f5ad42bc00d941a0b71c42abf00d5251cf2811519f00d7344d66b2602ef00d1390fb3c944c2400cdf6053820e776f00c58672ab425fa99⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨627,80044,0xd961402ebb088b300d58bc86ab5f0d1900d916f9ede9ab4a900d52efd0a66ef67500d78932b8f1e1be700d3856fd4fae131a00d5d0a7d00f89d7800d1786b414c2a97800d361e624dadd21200cbf979172579e5000c9926652658ab6f00c123a7a5859439e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨686,86008,0xcfda8f217bbe78400cfe856f9289ee8800cff163f5958e9e000cd3ba2fb2cf92f900cd70dd5821eb28100cd8f3175c6ffbb12ec3c8fc02b0032f100c78d6f11da6244100c914f40bfa89e3300d7854c16a778e2400d33a4bfd55a84e500d71ae11c6089ae000d1b9a92c74ed74200d56718294b4289200cff78e81a24994000d3713a31c5f232000cda2704a1fac81900cfc4be46a853a4500c944d5a9abc8ba500c5bb6039854895b00bd4a242e6bdcde300cfdbf91060c753500cfe9c0e80da7c3a00cff2cde47a9779100cd3d0f22383635900cd72497f2d282e200cd909d9cd23cc122ec3dc260b4f6cacd00c790789660ee45d00c91678ce3dcfe3f00d726fd78bd349ba00d33b0a44810f51300d5af3b1dbeae74f00d1bac201e4879ea00d5131fc6dee9ed500cff8f87087526f200d31dbd5842421a600cda3dc712ae987a00cf669614db0b89400c9465a6bef0ebb100c5586864daad30400bd4dbbdaf6b17a2⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨753,90447,0xcd1a9b28311eba600cd22b8c37efce8e0000000000000000000c972e90df255e9300c9afb8e05ff11940000000000000000000c1438c478a3db4400c3cf182cfe3144000d5078fe94d2e98900cfa1143d978b7b000d36bba93c5b4e2000cf157b47acd06f400d1b41f3b19c5c9b00cd285dc3a1ed90700cfad103d57f53f400c9d8430b7f9cc5c00cd0fa5b29a5fa1200c5654787e796d6900c1fb52b7ba794c100b969128c1c0129b0000000000000000000cd1c5e097c9b58b00cd247fd41c160de0000000000000000000c97611153e9f16500c9b2fe1968acdd30000000000000000000c150d2bb1c4913900c3d58f3d6b65b2100d390d986aa4107a00cfa33538b92f52900d3165283dc1ec5400cf16fad0f1971c900d14f4522ba842da00cd2a27ae20e669400cf4c900fe2f0dd800c9db9acb18f8f4d00cbab0b0242b750400c568cc58f4ea80b00c18b922a0922eb000b96d7a9fef71567⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨800,92962,0xc94a37d9b543a91000000000000000000000000000000000000c5c4490e99af275000000000000000000000000000000000000bdf4b6f0ad48f0500d1427d78f38ff7c00cbf89f1badba7c300cfb12d797d7267600cb46846da57398900cdf8d84a3d2f46c00c951e4fc51a099700cbe411c209bc06f00c70168437c0a85100c929ad7d6735ee800c13669b9ef398e100bf0ed1fac09f2fb00b538a80bb58008e000000000000000000000000000000000000c94d747ce2e4881000000000000000000000000000000000000c5c9f80b2049816000000000000000000000000000000000000bf04c365f43925d00cfeb6d9977417de00cbfcc530ee1f89500cf4c1fc9dc3ed7500cb495c12be2ce2c00cd84be8d988602e00c9552a6394aaeeb00cb7791619ae93bc00c7045eca554721e00c7d3bd51d94e54200c13c24efd3029ce00bda8c9234e9bd9100b53f44b4e722be5⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨869,94588,0xcd1cc826da6ff9f00c9256424383c94800cb79b46ffefacb800c773e512e2b93e700c9ae3c52be6498e00c573812308db5f500c78cd1270d40a5300c302299be450beb00c3ba7a162b8123c00bb8672d58364dee00b97b708a3b85e3800af88370aa037ea8⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨672,96506,0xc15b2b0771cdba100c168506cca225c900c170f2b880bc5a800bd63ff5954304a500bdad024fd08532200bdd69c2adade29a2eb3af0dedfa0482800b7421f708046c6d00b7bafd2a874c05300c9a103a27249b2b00c541352be19650100c90bf623307caaa00c38aed8b265a87000c7238ffd1142f9e00c176d49495ad3fa00c3f09fa804a6a8e00bdf1022f13d0bf300bfc81b93ae36cf000b9027ae1539ec6900b5818278484582700abfa6b521a988ce00c1600ff9ba02bdd00c16d355f125760500c175d7aac8f15e300bd6bebcfc6280ac00bdb4eec6427cf2900bdde88a14cd5ea22eb3f2d2058455eed00b74ccfbdef7ff9400b7c5ad77f68537b00cd0985506ec4ecc00c544ac2b8e3818200cb553b70cfbec1200c38f667ed8d49ba00c973495c43fb4a400c17bb986dde243700c73c35a7faf61d900bdf8eea585c87fa00c322698f07ece5d00b907d3080b3b5fb00b7eaec252c0884100ad083d870df2a99⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨845,98269,0xbd5cab316f31a5c00bd69b6484c6bdc70000000000000000000b96d030e113347f00b9ba41b24a285250000000000000000000b12dc743c71567c00b38187b29c5e61f00c5b0c5f42bdd2a300c14acc26b6eac9000c511157a0958dd600bf8f0927b69498100c323e2809928b6d00bd72d18b0987b4500bff1c3e0684063300b9edf2f8db2dd0400bbfdc6e5803f29200b5234fcfcda5bf100b1af62cfba1e45200a92032468327c5c0000000000000000000bd6745c50dc7e6100bd746dd556499a90000000000000000000b97e0f274751b6900b9cbf06af1c1131000000000000000002eb19bd4035cafc6c00b3a0a71aa118f9c00c9138e0a77edd1d00c15286d279fd08700c75bc15967e729b00bf99081c7b5039b00c573b26fc309d8d00bd7d9cd5838175f00c33cefb7e260ff200bb000471aa7bea100bf4495a420a837100b533e16c757138d00b512abea438146100a956899c94ad30a⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨997,99030,0xb96733739a1bc14000000000000000000000000000000000000b5a04f4d9579351000000000000000000000000000000000000adcb6818beae04000c1b4029ed2bd33300bd4c2c3792c2ad700c11167f9bb02e1700bb8e864d153bbaf00bf238145780ab7700b971e02643811fc00bbf5a3519fc44a600b5ea563bf32c66100b90cb0b302e97cf00b105718cc19e3da00adccf3aea0dc96600a503349e9475aa9000000000000000000000000000000000000b97929cd02fc4f0000000000000000000000000000000000000b5be769b4f3384d000000000000000000000000000000000000af353af42bec68c00c5159dab202e77900bd5905ce6db65d500c35c2a680425ab100bb9f3f94c63e81e00c173369e76dda5b00b9840cc6be9810000bf3f66fcf8b9fb700b704e82784e75b800bb562903f5b555400b124e8c31c2a3c200b1257f28306c73c00a54a6fc808175d4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1283,99286,0xc11531fc99b381000b95e80f5c2702c200bf5aabc1a5b651d00b7a57bb364c1ed100bd6fd02e379de8800b5883e1e4d0944400bb37b922eca374b00b1f8656cb48d7a600b73d1fe6d905ade00abcc88bb6f49ab000ad05a4c00ce744e00a1065c7bbe918fb⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨749,125780,0xb394b2ab08233ff00b3a67ffafbfb6a500b3b23117c0cc73a00af470370a1a2a0c00af89d7225aa6b7e00afafeadd6ec18942ea556bba96281af700a7ff78edf46dcc500a9614fede067feb00bf2ff1f48b9002c00b94b717b87e5d5e00bd2bca855dd909700b7371500e896c9100b9ee7f205e4f31f00b3ba2847bb5c0c800b742c4c9a1b9ad000afc8146ce5edbdf00b1e6d533bb876fb00a99d0791c07456800a757cecb1a8e85f009d33b13eb1fbe34⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨270,122122,0xaf81689fcb79b2200af918efde99e1b50000000000000000000ab4e70ae581098b00ab953c4e43a74130000000000000000000a1c1a03429bd8f000a52886283daec8700bb08a01e450043700b51f45f3f7c381c00b90cca9093537a300b3163a15f8efd0600b5cc8dc480ca5c900af9cdc0824730c000b33f21451d69bba00abc49be179a112800af126f12a6e2de400a5c6d34be9eb6ad00a36590d6fc4a85300994b707dc85ac20⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨307,119856,0xab851a3090afa29000000000000000000000000000000000000a77a4f880a549af0000000000000000000000000000000000009f487f6a20ff1ea00b5e63a6af6e071900b10865c6993d32f00b3f824e62c1f39d00af06199209b26ca00b1bc36c75dccd6b00ab9196fcf45a77500af3e8a83655f31a00a7be26f6c7ea90500ab1f11d495cba0700a1892c90211a33c009f743f7b571a3f800951ded5b8bd553e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨345,118684,0xb1d466d297030d600abfbdc960c607bc00afea264283d516700a9fc2ca14e8918c00adb2ffc5509af0800a7869c397e0f9dd00ab34f198d599c8c00a39877c228f0da000a7058ad7572a00c009bdd3d29547b2b0009b44d53420d56b4008f54f3168a94f75⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨290,119249,0xa351867d0c9eda000a35f58f5ee3abaa00a3686ced90fde8a009f10ee53ff28537009f4ab0dbe69d1d7009f6b9a05c5eabcc2e93e5e69776088d40097819c04886bb2000990aabcadfdcbd500adcc5639f1ffef200a7ee06485335b8100abdd734ec25090f00a5e83d65a7c865000a99ee6062bd9e3c00a36e9c3b3b00d0500a7189fa37e4da7b009f807c5448ccdd400a198c5d6e9cbfc6009937e0bcc8921740095ed0b89ed746c6008bc01534d3c2028⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨234,120192,0x9f45394d5833bd5009f524d5552e9c1800000000000000000009b0f5f348150d06009b4bc8785ab72a600000000000000000009155e13e4809ac80093c42f16cca1d8200a9bc645f7df2ec300a3d80579453223b00a7c9c63eb9ca9df00a1cfa4ee28137d900a58ce6ddfadaa53009f5b7195a7e887800a311abcf755f227009b743c13fffe74d009dc0f7f444bbdc7009559c770747464500931acf3213c82730087f531afe64f2ef⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨268,120422,0x9b458963cbd742a000000000000000000000000000000000000972e7e92699fc630000000000000000000000000000000000008dfc892f7c2d76f00a5ac75cab5ccfea009fc4325db13288300a3b94d84c34d391009dbcd14f1a3a5db00a180a160361c744009b4fdb14b4f96c8009f0d849741999de009767ac10c15cd070099d142c1abd1cef00912de806c370e23008f2a44f4b15e73f0083b81a8ecf66be5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨302,120534,0xa1a185d2670f842009bb5ae733b3d415009fad90ebab7c4180099ae1074261ab68009d7566dc7871049009742b98666e3cc9009b020269847a8fe0093452bc3033a5ff0095a6ee54c31d339008b7485408651c64008b06ec7524b0933007f0cb58c93b4851⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨238,121591,0x9313e5aec215a2700931f5130f0aa58e009326d14498705d6008db3c76175b0f84008f07dee02608139008f2211efb37a4902e838770c80c6f6ef00873006a72dd64940087a357a46147d56009d98227c05b80650097a731c3e036b48009b9ed0abaeff55c0095997923cf8fe5d0099605d0987ace2c00932bed674545e7c0095d0da9dceba21f008f32b1ff1ff1d3800914b7d87dc697db0087e9eabbad0cdb20085969145ba02b72007b694d7243f74cc⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨187,122542,0x8f08e96f02d9904008f13a6068ccb397000000000000000000089b29d00a01ad30008b0972a6a27fc08000000000000000002e8116bc7acbe97fd0083678144405fd3d0099860b9c9dc4bcf009390cbe7a16244d00978a02540f933e6009181e5feb37727c00954eb4b18fcc697008f1b27957ccc9970091c4675998e07a9008b29ae82f903818008d6cfc78e7b5b550085117671589b2fb0081d6cffe45740420077970f2340afbfe⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨225,122570,0x8b091bb3936e58800000000000000000000000000000000000085e619d002326870000000000000000000000000000000000007da01229fa38278009574f8765bce041008f7d816e66e74840093797539bb413cf008d70b5cf3ce7aca0091433f05e9de7e9008b118c0423ecde0008dbd9b7d59a17f6008720ab1e50da28e00897b9d7bb6766a6007fe2aecfc73a8d8007df20da521da06f0073684c6f726904d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,122460,0x9169917fa828d4e008b7001df3319511008f6e3bdb6bddfe300896408725ba433a008d398f0699376d500870744c9b4324cf0089ab773b43cf45a0083066adbd3e35ea00855b355395b8eb6007b313df82790e810079ac286a4da8216006dc09f5a0367a9c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,123089,0x81c9ffe8e374b730081dbd657c22eec50081e7bdc02c80df4007d71bb9c52fb866007db9506cb627a70007de1c7d2196479b00737e4785b18526a00770f70236a47d4e0077678d13516e1a2008d5e2e7cfd9e2f4008763a615e0f4814008b5fb71919250750085541d0c40607b400892805f6d2067910081ef9fd6f135701008584286b14ab179007dfb36328bd9871008117f1c2af3c5c000779f6fb58b6fe2100754dfbc7bcb5c99006b32ef41dc8bd4b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,123402,0x7db39be3f9b9bdc007dc4c221f8a7e8e0000000000000000000796960552d6802b0079b65a0255c71a800000000000000000006f75da97cc080090073254b1d4bdd9f80089477ce2d5329af00834bb4f94b4f5e30087484d996427f1100813d0fe1e6c39560085158e959df58f1007dd0974aa38c15c0081761f9f35748280079e904885379281007d2eaa3ac1611fd0073bcda3487ad7ad006fc7a6cf5b7e526005f9d73aaa69dc69⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,123039,0x79a7aa147a0c0ec000000000000000000000000000000000000757eb908662251b0000000000000000000000000000000000006b7d2314514907500852f895d4853859007f336ff95c31d710083318556b6e25dc007d27884b049ee5400810482d5ecc34810079b502a0cfd21cd007d64d101fe8e1020075c82f91ca431ce007929db6260fa528006f5872d8d7ad7f200657c25e895014d60057111bf4edd47be⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,122834,0x811b0bc174abd8f007b1ee24f97f9bb2007f1d0961bc01ee2007913aaec02086a0007be3fbb048b8e7300759308a0b3dd8400079439086e30138700718032082b2513c0073ea86dcc36ecd10067bb99eca7fba26005b30c4b082eab0b00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,124031,0x71344628070cc6d007146e895bf8f68e007151759dfa502e2006b860da97f50b15006d047a1c7da5c15006d24b30cc6c295b005f1210ed75398ab00634f2446655dd450063caccd02dfb13c007d04d799f81e85d00770743d3f0d0b81007b02a4ba6ff22260073ef747e0751eb60077a74fd876d36b6007158a60bad28d6b007504b53dfb91288006d390e54f96f0d5006f29936514f970b006509f3fa50e2c3e0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,125997,0x6d056f99da14a41006d148e0e0f2c4c6000000000000000000067366cdbc5553590067aef267cc94df50000000000000000000599ce05ecd9b7e1005f5996703a4a80e0077cbacc8b0c37c10071ccc104cb19e090075bffc58a65e4cb006fa92c65196da32007366bd50140f76e006d1e8fa220c5724006fb4e42c59a54c90067f9262c4407f3a006b117f7e4d8054c0061123e12255653f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,127485,0x67c0a7baf51796200000000000000000000000000000000000063241851e25a18700000000000000000000000000000000000055a9becb854dc6b00738750715a1ebb9006d8633a7cbdce3d007178cb56b15a8ad006b636b700a6bbd1006f29adae44e884f0067d5f80b93bde2d006b6831118ebe9f300638bcbd69aeadd40065e1e93b7113699005b9d2460c71c0b80000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,128675,0x6f44f444e7dd6a9006942b194c0cd7de006d3596544c6a15b0067224fb57940b3a0069e127476b02650006375b964b3544de00671a69094c6f9a6005f129451943949700616aba1edbcb2f00051fcf7fe4737ce90000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling23 : ℕ := 21122183897523145422819400898951494167141638858793875987513
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 23431950044949802388395906451799095223102480514244954399830
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

#print axioms bound23
end Fast.ShareR32K1N24
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
