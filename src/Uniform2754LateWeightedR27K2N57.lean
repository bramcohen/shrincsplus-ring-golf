import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N57

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,57,27⟩
def factors := Factors.ofNum 4288 5284 4467

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34be791d5b5a9900d34be791d5b5a9900d34be791d5b5a9900d54be791d5b5a9900d54be791d5b5a9900d54be791d5b5a9900d74be791d5b5a9900d74be791d5b5a9900d74be791d5b5a9900cf9ee1764b2314000cf4be791d5b5a9900d19ee1764b2314000d14be791d5b5a9900d39ee1764b2314000d34be791d5b5a9900d59ee1764b2314000d54be791d5b5a9900d79ee1764b2314000d74be791d5b5a9900d99ee1764b2314000d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨60,65538,0xd5ce0efda4ef3db00d5cecd61195b5740000000000000000000d72ac0a6e436d2600d72d54b2e92d8b80000000000000000000d74aeb6b9ddc87b00d75ebb411aa2cad00d90d31cde8257b700d5059a78a7f5d0700d9674d6b85dfec200d55d4f74dbd5ed100d9df030f496769500d5cf4f16f6917a600db3e5c557580b0400d72ef78a7ecb5fa00db9ee923313584700d76adb4246bc5af00dbb79808bfceade00d1b37c74dfc03c80000000000000000000d725df074df2f3800d72659d5346b2d80000000000000000000d77bbed7eb2782f00d77f12546c8ecb50000000000000000000d7a3382e37d6b7a00d7bcc70b600d7ba00d57adff95431b7200d54cf7446ddbaca00d5f9a6f96ee3f1300d5bc7dc9a6415e100d750ea437a0dec600d726ad7fa2bab8f00d7bf3c69e780e5e00d7812ea70951a6300d9217d39d143d8800d7cc6b54e33175d00d91eb18ad647f3e00d1de69eefd4bc06⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨78,65538,0xd72d37cb2974448000000000000000000000000000000000000d70c55a8495fa03000000000000000000000000000000000000d3fec631691520900db2c12f2593851600d713ccc3bf6646f00db45ea35dd451e800d729958419f58b600db540e275482be600d72e2a325eeccf800db4896e70b9c98200d71098d5531fd8e00d9fff86ea86e8cc00d529c11edc9bf2900d5fd5a4a1a55bcf00cf1cb8251e14a19000000000000000000000000000000000000d77f1b02a5d0e5c000000000000000000000000000000000000d754deb2e023471000000000000000000000000000000000000d54127c445f3f4c00d7ab6e50509812c00d75f0beb0aadd3f00d7d0e01fad63ffa00d77aafba822f55700d7e5d01e811f5c300d78053b84a8ba7200d7d6964afdb2f1600d75a5e5bb9f780300d76e00eabcb706800d577cf8fb72461d00d35a2825dae183c00cf5da84ea3496fb⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨194,69101,0xd7be8913fd9221300d75beb35ffef27500d79de4c33933ca600d73c9d0792dcd9400d764f79837a1e4d00d7024fa6edbad7100d7121ca21a21ad900d55f584e2f80ea900d53e27b322498ae00d30faf615799c8e00cfa23e783a2d0f900cb0fc3470d29cfe⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨330,76373,0xd3e184dbf53002d00d3eaa8db2ba361b00d3f0a9b2fdcd34900d1de4343852480400d307f8f947645d300d3162070a2d01e300cb7a00ab640f18300cdf2e954d5223f600cf4d8ec9b6cc66600db02c31b2d2ed3800d5b4ead8e5b5c5200d9ad3af1410265300d562baa5c1863e400d944bb8206cf04700d3f4c0bd74be8a400d7aab37059e3cda00d31f1bc30096e1f00d595878caec0dee00cf810766e66aa7500cf301e10d4553ca00c59b3cd0fc9a41a00d3dec2d91116cab00d3e7e6d8478a29900d3ede7b019b3fc500d1dab0ef7cd096100d3062fcf433a68200d31457469ea629300cb6cb45908381b600cdec432ba736c0f00cf4a3bb51fd6a7300d776c326bf5a27000d5b2b4f1994154d00d7380ebe0afa11000d560e74c060d8c100d5d9acfb15373a400d3f1feba90a552200d538c313a02f1c000d31d5298fc6cece00d32aa82fe2ea02200cf7db4524f74e8200cba38b825c6f44000c58807a2748bf64⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨465,81541,0xd18f1723b13213100d19666c5b9662930000000000000000000cf6fd410fe7100400cf9392127d59e770000000000000000000c92c7f4563df7fc00cb44fa68593791e00d7fe949df8b6cf600d3a4a8cfbd6446b00d78bc7c15937d9500d33e2eea8f47d8d00d7153d7a9c8e7b700d19b757f6ba8f8f00d54f470235182e300cfab29660fb5e8200d3207d954f448b700cbd2e4a66e34f9100cb23b6c9367f8dc00c1f339cc72acb720000000000000000000d189e342f45664700d1912abb33224470000000000000000000cf693d370700c5200cf8cd691d9933fa0000000000000000000c915472c12d327e00cb385835ff5d67000d573692f50572ae00d3a020f040eec6500d5212ce84562b6500d33a92fd624872200d3966308f8f481b00d19633e5236b87c00d1ede866eea4e5f00cfa456a3837f1bf00cfab07fddcd8bee00cbc5a204639955900c7a21656e4a784b00c1a5b77802602ed⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,85119,0xcf2b385d860dee5000000000000000000000000000000000000cd07fdd83685cd0000000000000000000000000000000000000c5fff0aebe175c600d5ad57015d5a1dc00d15bfe3988566dc00d53e293515bb71f00cff5bd757095ca300d3a5b1614e665cd00cf2fd0ed44e2ec900d1db44ecb87983a00cd1e2dae09ef6a200cf6dc471db1371d00c7e16fc4886526000c760b9419aabbf700bdf528e692912a2000000000000000000000000000000000000cf242c847798d2e000000000000000000000000000000000000cbfea9a8beac4f0000000000000000000000000000000000000c5c8c4627b333ee00d3393d137de1bfa00d155a0881dd975900d1d282aebea626900cfebc16ebecd43a00d13637bf4f35e9b00cf28b8f73dd11a100cf5fa7a5d3b705100cd154c99a5fd4e700cd106dbaed741a000c7c281961014c1f00c5004c68824ccac00bd9a0fde3e539f3⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨459,88159,0xcfd79eb9ba173a300cdf4d9fd34417a100cf524d7bebc7c7b00cd5910195eb5d1100cdab8176e41133400cb851c50ddee8ad00cbc23d3a9e4c96d00c9429b32cb6242c00c931e781a8bac6e00c36b3cfd05af8ef00c11a0c4b6718ce900b94313d910fd574⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨315,91265,0xc7b213b01621abf00c7bfd893342e50e00c7c8e39ebe6736900c50befca99e088600c5398e226eb203c00c5538c4b89b3b0570bd14445a859c98900bf504b32ed8141c00bfc0bc9947e892300cfa77dd4d40c41400cb4db3a125c120e00cf217e73110209d00c9b781d2a20b35800cd5683bc6f1953b00c7cf0cd844c6bc000cb46b0e2807aaa500c5640ac9690ae5600c77292830c6ef0800c102c6c062a89c200bf23f6962f86a3300b5ced44944003c800c7b3252acdee18b00c7c0ea0debfabdb00c7c9f5197633a3700c50ce517052474700c53a836ed9f5efc00c5548197f4f79c570bd19a7933ee571000bf520ce9fd35cfa00bfc27e50579d20100cf139ade52871f000cb4e63a30354c1100cd7b31b488a360900c9b86d600a6447f00cbc30c636037f4500c7d01e52fc9328e00c9b2df33c3c3e9d00c5650015d44ed1600c5fa2a8b6d0fe1800c103a79bea82e3200bd89f0339b6eb5800b5d38d80833f3dc⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨379,93697,0xc3fb41e3fc053e800c50546294b4c0530000000000000000000c1455e584db767400c17947b6d7ef4400000000000000000000b9dbd7aa88eadf800bbc788f4b5956d500cd04654c72932bf00c795f80bb751c7c00cb5adcf2ee194cc00c70437db762400300c990161f203a31100c50a991da261ead00c77ba68aaa4fd5700c19be4aa8851b0100c3d74514e5d624000bd42e5e8235bd9900bb9d8e8c6179b8c00b339ade898c906a0000000000000000000c5039dd5d85077700c50b4636a4a9e870000000000000000000c14fbd0f900186500c183ba18857e29f0000000000000000000b9fbd55e805783600bbdcd31f6149dd800cf2a287d28b0c3b00c79e42f87f28bef00cd8d2a3da8e0b8000c70999ca0b0b67e00cbca1b5463c6a1400c5109b527ce262400c9b2b5118642a9500c1a66386df4b2e700c70dce7cc6d568f00bd4db560b70f6b300bdd987d87d1c7fa00b3392cd2f023b8f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨817,94685,0xc12e8c39b6cbe46000000000000000000000000000000000000bda81b87c15eb5a000000000000000000000000000000000000b78b4e9e53f73c500c932ab527afc3a000c3dc059a473994900c794fd64bc932a300c32ed0edf8bc60c00c5d1235c6ed320500c13594a9d20f3ff00c3bc4ce92783a6800bdddee125bf8eb600c11b389384ccce600b956d7cc1129df100b7e8be2e505fba400af3f3f319082402000000000000000000000000000000000000c13d53a992f3315000000000000000000000000000000000000bdc420c222295cd000000000000000000000000000000000000b7c8de9a434850f00cb5f246ad1120e100c3ef62d468f225200c9cfb8a3f86c01a00c33bb7671a3b39f00c90a4bce9b32bf300c1447581c43deb800c5fcbb90775e9df00bdfa88791000f7500c3444b27e96f01d00b97a1e552240aa800bb17cf6163e3ce100af9e680981dcea3⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨922,94979,0xc7988c72c1daed700c126bd82cc434ea00c70cea260e05ebc00bf7779b9f6bc39300c53358e40f0a5c800bd810fd81d52d0300c321a79068bc2cb00bb24bc1b7e83ec700bf6151bfd50907c00b581949c58ce15600b723176d9d9410c00aba6da0d7072ecc⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨522,100653,0xb9e2b518b371f6000b9f25730815bf4000b9fc9ba65143d8c00b722494ef34ad5300b74fa70ee48cd4e00b769806a130980370af7d65d9226ed1500b18542c08c3adf200b3011b817f098ae00c34a654fc3b252b00bdc0cf6dca8685100c19a35ed2fdceca00bd0c4bb6c21751400bfb9c5932f74a8d00bb01cd33751252500bd876e01d8aa63c00b779e78d21b948100b9bf042902792a300b327580bdf88cb500b1b210a78511e3000a9312dbaaffec0a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨308,101551,0xb725185725490e100b72da886cf2ca330000000000000000000b375e27c32a860900b3ab6b766d82bbb0000000000000000000ad208307f76f0ca00af08c52c678981000bf91255ed61259c00bb0c0d51545672300bdeea628926230200b93edb688c83d5600bd0a7f3573d207600b7339f8f84d7cf200b9e250ac336e74100b3cf0dc6fd575be00b72a822786cd37f00af73f381c51ebdb00af12b1124bc2e7b00a56e13d01e5ef11⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨362,101603,0xb36f35ca5ac6b11000000000000000000000000000000000000aff9560f4277f52000000000000000000000000000000000000a9d8ece5fe87fc900bbe7d1693411e6b00b7437c43196396500bb2d256f69ca7e800b581e4d94498e7a00b946593a5e6855c00b3773abf0ebd0cf00b72a1db0b001b9c00b119656b82f2cfd00b37340e7f64139900ab8fa133192e98f00ab4342889e1bad400a18b3c92f25b5a9⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨444,101819,0xb92d3df1031cb8a00b38bb5ebaf1fc1e00b772c820168fa7100b1d649d017cb7f200b58f0f3bc04c71100afc45134a52cdd000b36501d353143a400ad42ace3c5306ec00afa254ae54aee3e00a77c848b26c95e600a7615e7ba9ed5cb009d79b7515c95e95⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,103005,0xabeef650aa1e77600abfef7c7b98b30400ad04bd7063aaeb800a91ea0dbb287d7e00a94c41b3f43b54e00a9664149f71334e70a150182e1140ff900a36acd57972e49900a3e09815b587e9400b57513bb9ad841600afe290077cbbe1600b3c4881af8accec00af19d943268c0e300b1dbe02975bcac400ad0852270a10c3d00af9a080237b0db600a976c0af64c184200abbfe19e6279df300a5145784e60178500a394725790cde79009b0d9df52827b60⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨269,103989,0xa929ba55c310b5c00a93280fca2e6cf40000000000000000000a56d91f4688ff0000a5a2fc9d2949eb100000000000000000009f13c7d241377a3009ff3324772e17a900b1c136e21de915a00ad1f41da94e0f7a00b10e50ef7a43b6700ab4d4e369347baf00af1baf7869e8c7300a9389ded35296db00abf1fb67eceadd100a5c68e260e3d2eb00a928715922699e700a15e3eb10bfbc2200a10dd0c753392b5009757d1d968fb436⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨336,104124,0xa571d5f08315661000000000000000000000000000000000000a1ecc5f6d54ee320000000000000000000000000000000000009bc8ba421f0983200af0ecca0c73482e00a957e7f8d1cdbfe00ad461630e02812100a78fe146ac3ba4200ab580b6ed1186cb00a57a033778d46d900a93159d8d22ec4900a312dc58991352900a570c7ae05498da009d7c651094f81eb009d4252c5648f9f800937af668fb820ac⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104295,0xab4b4ce180725b500a5a1111c8e31d8600a98e078b7a2eb5c00a3e3a8668a9e75c00a7a1d03735257e800a1c5635bf2e588800a56c831ee608844009f3b584c6b4861500a1a1ab2d78de9320099719fe385fe78b009963093f730da15008f54b4dd2cde391⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105018,0x9df4ac03b1a7f2b009f0204070f345ee009f07240cfc69290009b237c06d032cc0009b4e7e6b02ccb27009b66ced1de5762f00934ddcd0faac30000957be4e272b6b300095e69797ce503f600a7913831f737f7400a1f7ac2d4c44c5b00a5dd6f6c7af732500a1208eacc0ee6c300a3ed3d96a647623009f0a88e9de68bec00a1a26847653042a009b76168dbefa4d3009dc723027983e8200971521e91f8a34b009575c1dae2024ef008bf235fb8765fc4⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105313,0x9b2f00b16a9d053009b37931f5c0b5f500000000000000000009778a2adf1baa1d0097ac2c5e504a13600000000000000000009112ed5ad0b4981009309c34a9b45b7e00a3d937419ad3177009f28acfa68d2dbd00a31961db18b6a86009d54485a45260c400a124a0d6e6175ec009b3d74c87d8b904009dfe9e929b52f7a0097cdf055bd278f4009b311301b030b3800936a298987a22140091fc3ccfea82cfd008944853924036a2⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104755,0x976e2651ab9c34e00000000000000000000000000000000000093e63d6ce3b5ce10000000000000000000000000000000000008d7bdccba72d1a100a1122eb07648868009b5802c8ee80e63009f47d041eca0ef700998d469604a3428009d57fbba4b819de009776154e5d310b0009b2fdfeeb59381200950ef0cb765569200976c94ecd95fef6008f6bee9b8bfd3a5008da87c3b446f977008118a43c23ab84c⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104597,0x9d36f5ed10cb4c5009785f34fd6b8735009b7387e78e208350095c179d3cfb9de8009982f0f9f9db4ce0093a0b3a28f928a100974c8452f8a4ab2009118ba21b9f2086009368d155c6a11190089d53bdc04b540c00859022e0a2ae0b100795b7c102d8e5a8⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105830,0x8f86d6026fc84f4008f9a1a3776bf091008fa502d92c99e12008b6e97c00697cd3008bce3d8589c6fea008bfd5453784189a00812e060e8d8b36b008565899688c624a0085e8575509aa194009959e7514140cd20093af9de1fb9cf54009795f223392f5700091e6330facd3dbb009597307ae7ca43b008fac71b0df96efe009344e564ffb596a008d0d89fc4156850008f25df49bee91ab00871ad5f1d78af42007d43c06f077a84100000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107756,0x8b8bf6ea8d15e61008b9d7a6de11811d00000000000000000008774ea359b1e3b20087d3ccfca5e141000000000000000000007bc6fe7a0afd788008170ae73a16291800956c5539ff13f9d008fc3294af255c180093a345feaa0f032008df1553262f22b800919aee7ca90bfba008ba91b2adc660b3008f44381af8f742e0089072a25e4492ed008b3ba15ed971a96008323e67ad3b16790000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109010,0x8793d81385682ce000000000000000000000000000000000000839cdbce34cfc4d00000000000000000000000000000000000077d52cf75e4c55e00917134ddb9c2df3008bc6f286894f962008fa416fdcbdba290089efb045aa857eb008d97187d8d91cf90087a1d84eadbaea6008b3f2348d0a80ae0083f54a8487f6ce90087398f6a3fa34f6007db8c00de04c46c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109970,0x8d6d28bf0c8fcbb0087c04547f319bbe008b9b1ab2d5da4250085e2576cb4b10160089872412220530d00838b43279cf15890087264c91f62746e007fa5b1296d6ee0a0081fe0f3a5fa99ce00751871c182798450000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2609677258495254490004928354506434354704924963477039721677047921

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N57
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
